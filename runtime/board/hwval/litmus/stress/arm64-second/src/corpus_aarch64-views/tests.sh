#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+dmb.st+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/2+2W+dmb.st+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.st+dsb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB ST      | DSB ST      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.st+dsb.st.t
$KIT_WRAP ./2+2W+dmb.st+dsb.st.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.st+dsb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/2+2W+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.st+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB ST      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/2+2W+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f 2+2W+dsb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/2+2W+dsb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.st+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DSB ST      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dsb.st+po.t
$KIT_WRAP ./2+2W+dsb.st+po.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/2+2W+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.sts

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DSB ST      | DSB ST      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dsb.sts.t
$KIT_WRAP ./2+2W+dsb.sts.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f DSBST-leak.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/DSBST-leak.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 DSBST-leak
"A plain store promised early, then DSB ST and a stale read"

{
 0:X1=z; 0:X3=d; 0:X5=y;
 1:X1=y; 1:X3=z;
}
 P0          | P1           ;
 LDR W0,[X1] | MOV W2,#1    ;
 MOV W2,#1   | STLR W2,[X1] ;
 STR W2,[X3] | STLR W2,[X3] ;
 DSB ST      |              ;
 LDR W4,[X5] |              ;

exists (0:X0=1 /\ 0:X4=0)
Generated assembler
EOF
cat DSBST-leak.t
$KIT_WRAP ./DSBST-leak.exe -q $LITMUSOPTS || echo "KIT: DSBST-leak.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+dmb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/ISA2+dmb.st+dmb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+dmb.st+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1          | P2                  ;
 MOV W0,#1   | LDR W0,[X3] | LDR W0,[X4]         ;
 STR W0,[X1] | DMB ST      | EOR W2,W0,W0        ;
 DMB ST      | MOV W2,#1   | LDR W5,[X1,W2,SXTW] ;
 MOV W2,#1   | STR W2,[X4] |                     ;
 STR W2,[X3] |             |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+dmb.st+dmb.st+addr.t
$KIT_WRAP ./ISA2+dmb.st+dmb.st+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+dmb.st+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+dsb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/ISA2+dmb.st+dsb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+dsb.st+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1          | P2                  ;
 MOV W0,#1   | LDR W0,[X3] | LDR W0,[X4]         ;
 STR W0,[X1] | DSB ST      | EOR W2,W0,W0        ;
 DMB ST      | MOV W2,#1   | LDR W5,[X1,W2,SXTW] ;
 MOV W2,#1   | STR W2,[X4] |                     ;
 STR W2,[X3] |             |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+dmb.st+dsb.st+addr.t
$KIT_WRAP ./ISA2+dmb.st+dsb.st+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+dsb.st+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+datapair00.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+datapair00.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+datapair00

{
 int64_t x=0;
 int64_t y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1           ;
 LDR X0,[X1]    | LDR X0,[X2]  ;
 MOV X9,#1      | EOR X3,X0,X0 ;
 STP X0,X9,[X2] | ADD X3,X3,#1 ;
                | STR X3,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+datapair00.t
$KIT_WRAP ./LB+datapair00.exe -q $LITMUSOPTS || echo "KIT: LB+datapair00.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+datapair01+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+datapair01+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+datapair01+dmb.ld

{
 int64_t x=0;
 int64_t y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1             ;
 LDR X0,[X1]    | LDR X0,[X2,#8] ;
 MOV X9,#1      | DMB LD         ;
 STP X0,X9,[X2] | MOV X9,#1      ;
                | STR X9,[X1]    ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+datapair01+dmb.ld.t
$KIT_WRAP ./LB+datapair01+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: LB+datapair01+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+datapair01-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+datapair01-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+datapair01-post

{
 int64_t x=0;
 int64_t y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0                 | P1             ;
 LDR X0,[X1]        | LDR X0,[X2,#8] ;
 MOV X9,#1          | EOR X3,X0,X0   ;
 STP X0,X9,[X2],#16 | ADD X3,X3,#1   ;
                    | STR X3,[X1]    ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+datapair01-post.t
$KIT_WRAP ./LB+datapair01-post.exe -q $LITMUSOPTS || echo "KIT: LB+datapair01-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+datapair01.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+datapair01.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+datapair01

{
 int64_t x=0;
 int64_t y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1             ;
 LDR X0,[X1]    | LDR X0,[X2,#8] ;
 MOV X9,#1      | EOR X3,X0,X0   ;
 STP X0,X9,[X2] | ADD X3,X3,#1   ;
                | STR X3,[X1]    ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+datapair01.t
$KIT_WRAP ./LB+datapair01.exe -q $LITMUSOPTS || echo "KIT: LB+datapair01.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+datapair10-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+datapair10-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+datapair10-post

{
 int64_t x=0;
 int64_t y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0                 | P1           ;
 LDR X0,[X1]        | LDR X0,[X2]  ;
 MOV X9,#1          | EOR X3,X0,X0 ;
 STP X9,X0,[X2],#16 | ADD X3,X3,#1 ;
                    | STR X3,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+datapair10-post.t
$KIT_WRAP ./LB+datapair10-post.exe -q $LITMUSOPTS || echo "KIT: LB+datapair10-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+datapair10.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+datapair10.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+datapair10

{
 int64_t x=0;
 int64_t y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1           ;
 LDR X0,[X1]    | LDR X0,[X2]  ;
 MOV X9,#1      | EOR X3,X0,X0 ;
 STP X9,X0,[X2] | ADD X3,X3,#1 ;
                | STR X3,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+datapair10.t
$KIT_WRAP ./LB+datapair10.exe -q $LITMUSOPTS || echo "KIT: LB+datapair10.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+datapair11.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+datapair11.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+datapair11

{
 int64_t x=0;
 int64_t y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1             ;
 LDR X0,[X1]    | LDR X0,[X2,#8] ;
 MOV X9,#1      | EOR X3,X0,X0   ;
 STP X9,X0,[X2] | ADD X3,X3,#1   ;
                | STR X3,[X1]    ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+datapair11.t
$KIT_WRAP ./LB+datapair11.exe -q $LITMUSOPTS || echo "KIT: LB+datapair11.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.ld+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dmb.ld+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.ld+dmb.st

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DMB LD      | DMB ST      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.ld+dmb.st.t
$KIT_WRAP ./LB+dmb.ld+dmb.st.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.ld+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.ld+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dmb.ld+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.ld+dsb.st

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DMB LD      | DSB ST      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.ld+dsb.st.t
$KIT_WRAP ./LB+dmb.ld+dsb.st.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.ld+dsb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dmb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.st+addr

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1                  ;
 LDR W1,[X0] | LDR W1,[X3]         ;
 DMB ST      | EOR W2,W1,W1        ;
 MOV W2,#1   | MOV W4,#1           ;
 STR W2,[X3] | STR W4,[X0,W2,SXTW] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.st+addr.t
$KIT_WRAP ./LB+dmb.st+addr.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.st+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.st+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dmb.st+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.st+ctrl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 DMB ST      | CBNZ W1,LC00 ;
 MOV W2,#1   | LC00:        ;
 STR W2,[X3] | MOV W2,#1    ;
             | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.st+ctrl.t
$KIT_WRAP ./LB+dmb.st+ctrl.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.st+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.st+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dmb.st+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.st+data

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 DMB ST      | EOR W2,W1,W1 ;
 MOV W2,#1   | ADD W2,W2,#1 ;
 STR W2,[X3] | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.st+data.t
$KIT_WRAP ./LB+dmb.st+data.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.st+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.st+dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dmb.st+dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.st+dsb.ld

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DMB ST      | DSB LD      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.st+dsb.ld.t
$KIT_WRAP ./LB+dmb.st+dsb.ld.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.st+dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.st+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dmb.st+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.st+dsb.st

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DMB ST      | DSB ST      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.st+dsb.st.t
$KIT_WRAP ./LB+dmb.st+dsb.st.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.st+dsb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f LB+dmb.st+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dmb.st+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f LB+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f LB+dsb.ld+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dsb.ld+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dsb.ld+dsb.st

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DSB LD      | DSB ST      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dsb.ld+dsb.st.t
$KIT_WRAP ./LB+dsb.ld+dsb.st.exe -q $LITMUSOPTS || echo "KIT: LB+dsb.ld+dsb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dsb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dsb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dsb.st+addr

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1                  ;
 LDR W1,[X0] | LDR W1,[X3]         ;
 DSB ST      | EOR W2,W1,W1        ;
 MOV W2,#1   | MOV W4,#1           ;
 STR W2,[X3] | STR W4,[X0,W2,SXTW] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dsb.st+addr.t
$KIT_WRAP ./LB+dsb.st+addr.exe -q $LITMUSOPTS || echo "KIT: LB+dsb.st+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dsb.st+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dsb.st+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dsb.st+ctrl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 DSB ST      | CBNZ W1,LC00 ;
 MOV W2,#1   | LC00:        ;
 STR W2,[X3] | MOV W2,#1    ;
             | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dsb.st+ctrl.t
$KIT_WRAP ./LB+dsb.st+ctrl.exe -q $LITMUSOPTS || echo "KIT: LB+dsb.st+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dsb.st+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dsb.st+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dsb.st+data

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 DSB ST      | EOR W2,W1,W1 ;
 MOV W2,#1   | ADD W2,W2,#1 ;
 STR W2,[X3] | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dsb.st+data.t
$KIT_WRAP ./LB+dsb.st+data.exe -q $LITMUSOPTS || echo "KIT: LB+dsb.st+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dsb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dsb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dsb.st+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DSB ST      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X0] ;
 STR W2,[X3] |             ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dsb.st+po.t
$KIT_WRAP ./LB+dsb.st+po.exe -q $LITMUSOPTS || echo "KIT: LB+dsb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dsb.st+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dsb.st+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dsb.st+popl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 DSB ST      | MOV W2,#1    ;
 MOV W2,#1   | STLR W2,[X0] ;
 STR W2,[X3] |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dsb.st+popl.t
$KIT_WRAP ./LB+dsb.st+popl.exe -q $LITMUSOPTS || echo "KIT: LB+dsb.st+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dsb.sts

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DSB ST      | DSB ST      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dsb.sts.t
$KIT_WRAP ./LB+dsb.sts.exe -q $LITMUSOPTS || echo "KIT: LB+dsb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+pair-tworeads0.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+pair-tworeads0.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+pair-tworeads0

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z=7;
 0:X1=x; 0:X2=y; 0:X3=z;
 1:X1=x; 1:X2=y;
}
 P0             | P1           ;
 LDR X4,[X1]    | LDR X0,[X2]  ;
 LDR X5,[X3]    | EOR X3,X0,X0 ;
 STP X4,X5,[X2] | ADD X3,X3,#1 ;
                | STR X3,[X1]  ;

exists (0:X4=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+pair-tworeads0.t
$KIT_WRAP ./LB+pair-tworeads0.exe -q $LITMUSOPTS || echo "KIT: LB+pair-tworeads0.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+pair-tworeads1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+pair-tworeads1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+pair-tworeads1

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z=7;
 0:X1=x; 0:X2=y; 0:X3=z;
 1:X1=x; 1:X2=y;
}
 P0             | P1             ;
 LDR X4,[X1]    | LDR X0,[X2,#8] ;
 LDR X5,[X3]    | EOR X3,X0,X0   ;
 STP X4,X5,[X2] | ADD X3,X3,#1   ;
                | STR X3,[X1]    ;

exists (0:X4=1 /\ 1:X0=7)
Generated assembler
EOF
cat LB+pair-tworeads1.t
$KIT_WRAP ./LB+pair-tworeads1.exe -q $LITMUSOPTS || echo "KIT: LB+pair-tworeads1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+stadd-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/LB+stadd-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+stadd-dmb.ld+dmb.sy
"No-result atomic (STADD) read, DMB LD, write; DMB SY in P1"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STADD W0,[X1] | DMB SY      ;
 DMB LD        | MOV W2,#2   ;
 MOV W2,#1     | STR W2,[X3] ;
 STR W2,[X3]   |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+stadd-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+stadd-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+stadd-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb+addr-CAS-rfi-LDAPR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb+addr-CAS-rfi-LDAPR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb+addr-CAS-rfi-LDAPR-addr
"MP: CAS address-dependent on the flag read, LDAR re-read, then address-dependent LDR of the data"

{
 0:X1=z; 0:X2=x;
 1:X1=z; 1:X2=x; 1:X4=y;
}
 P0          | P1                   ;
 MOV W0,#1   | MOV W11,#1           ;
 STR W0,[X1] | LDR W0,[X2]          ;
 DMB SY      | EOR W8,W0,W0         ;
 STR W0,[X2] | ADD X9,X4,W8,SXTW    ;
             | MOV W3,#0            ;
             | CAS W3,W11,[X9]      ;
             | LDAPR W5,[X4]        ;
             | EOR W6,W5,W5         ;
             | LDR W10,[X1,W6,SXTW] ;

exists (1:X0=1 /\ 1:X5=1 /\ 1:X10=0)
Generated assembler
EOF
cat MP+dmb+addr-CAS-rfi-LDAPR-addr.t
$KIT_WRAP ./MP+dmb+addr-CAS-rfi-LDAPR-addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb+addr-CAS-rfi-LDAPR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb+addr-CAS-rfi-LDAR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb+addr-CAS-rfi-LDAR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb+addr-CAS-rfi-LDAR-addr
"MP: CAS address-dependent on the flag read, LDAR re-read, then address-dependent LDR of the data"

{
 0:X1=z; 0:X2=x;
 1:X1=z; 1:X2=x; 1:X4=y;
}
 P0          | P1                   ;
 MOV W0,#1   | MOV W11,#1           ;
 STR W0,[X1] | LDR W0,[X2]          ;
 DMB SY      | EOR W8,W0,W0         ;
 STR W0,[X2] | ADD X9,X4,W8,SXTW    ;
             | MOV W3,#0            ;
             | CAS W3,W11,[X9]      ;
             | LDAR W5,[X4]         ;
             | EOR W6,W5,W5         ;
             | LDR W10,[X1,W6,SXTW] ;

exists (1:X0=1 /\ 1:X5=1 /\ 1:X10=0)
Generated assembler
EOF
cat MP+dmb+addr-CAS-rfi-LDAR-addr.t
$KIT_WRAP ./MP+dmb+addr-CAS-rfi-LDAR-addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb+addr-CAS-rfi-LDAR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb+addr-CAS-rfi-LDR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb+addr-CAS-rfi-LDR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb+addr-CAS-rfi-LDR-addr
"MP: CAS address-dependent on the flag read, LDAR re-read, then address-dependent LDR of the data"

{
 0:X1=z; 0:X2=x;
 1:X1=z; 1:X2=x; 1:X4=y;
}
 P0          | P1                   ;
 MOV W0,#1   | MOV W11,#1           ;
 STR W0,[X1] | LDR W0,[X2]          ;
 DMB SY      | EOR W8,W0,W0         ;
 STR W0,[X2] | ADD X9,X4,W8,SXTW    ;
             | MOV W3,#0            ;
             | CAS W3,W11,[X9]      ;
             | LDR W5,[X4]          ;
             | EOR W6,W5,W5         ;
             | LDR W10,[X1,W6,SXTW] ;

exists (1:X0=1 /\ 1:X5=1 /\ 1:X10=0)
Generated assembler
EOF
cat MP+dmb+addr-CAS-rfi-LDR-addr.t
$KIT_WRAP ./MP+dmb+addr-CAS-rfi-LDR-addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb+addr-CAS-rfi-LDR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb+addr-XCL-rfi-LDAPR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb+addr-XCL-rfi-LDAPR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb+addr-XCL-rfi-LDAPR-addr
"MP: LDXR address-dependent on the flag read, STXR, LDAR re-read, then address-dependent LDR of the data"

{
 0:X1=z; 0:X2=x;
 1:X1=z; 1:X2=x; 1:X4=y;
}
 P0          | P1                   ;
 MOV W0,#1   | MOV W11,#1           ;
 STR W0,[X1] | LDR W0,[X2]          ;
 DMB SY      | EOR W8,W0,W0         ;
 STR W0,[X2] | ADD X9,X4,W8,SXTW    ;
             | LDXR W3,[X9]         ;
             | STXR W7,W11,[X4]     ;
             | LDAPR W5,[X4]        ;
             | EOR W6,W5,W5         ;
             | LDR W10,[X1,W6,SXTW] ;

exists (1:X0=1 /\ 1:X7=0 /\ 1:X5=1 /\ 1:X10=0)
Generated assembler
EOF
cat MP+dmb+addr-XCL-rfi-LDAPR-addr.t
$KIT_WRAP ./MP+dmb+addr-XCL-rfi-LDAPR-addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb+addr-XCL-rfi-LDAPR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb+addr-XCL-rfi-LDAR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb+addr-XCL-rfi-LDAR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb+addr-XCL-rfi-LDAR-addr
"MP: LDXR address-dependent on the flag read, STXR, LDAR re-read, then address-dependent LDR of the data"

{
 0:X1=z; 0:X2=x;
 1:X1=z; 1:X2=x; 1:X4=y;
}
 P0          | P1                   ;
 MOV W0,#1   | MOV W11,#1           ;
 STR W0,[X1] | LDR W0,[X2]          ;
 DMB SY      | EOR W8,W0,W0         ;
 STR W0,[X2] | ADD X9,X4,W8,SXTW    ;
             | LDXR W3,[X9]         ;
             | STXR W7,W11,[X4]     ;
             | LDAR W5,[X4]         ;
             | EOR W6,W5,W5         ;
             | LDR W10,[X1,W6,SXTW] ;

exists (1:X0=1 /\ 1:X7=0 /\ 1:X5=1 /\ 1:X10=0)
Generated assembler
EOF
cat MP+dmb+addr-XCL-rfi-LDAR-addr.t
$KIT_WRAP ./MP+dmb+addr-XCL-rfi-LDAR-addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb+addr-XCL-rfi-LDAR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb+addr-XCL-rfi-LDR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb+addr-XCL-rfi-LDR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb+addr-XCL-rfi-LDR-addr
"MP: LDXR address-dependent on the flag read, STXR, LDAR re-read, then address-dependent LDR of the data"

{
 0:X1=z; 0:X2=x;
 1:X1=z; 1:X2=x; 1:X4=y;
}
 P0          | P1                   ;
 MOV W0,#1   | MOV W11,#1           ;
 STR W0,[X1] | LDR W0,[X2]          ;
 DMB SY      | EOR W8,W0,W0         ;
 STR W0,[X2] | ADD X9,X4,W8,SXTW    ;
             | LDXR W3,[X9]         ;
             | STXR W7,W11,[X4]     ;
             | LDR W5,[X4]          ;
             | EOR W6,W5,W5         ;
             | LDR W10,[X1,W6,SXTW] ;

exists (1:X0=1 /\ 1:X7=0 /\ 1:X5=1 /\ 1:X10=0)
Generated assembler
EOF
cat MP+dmb+addr-XCL-rfi-LDR-addr.t
$KIT_WRAP ./MP+dmb+addr-XCL-rfi-LDR-addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb+addr-XCL-rfi-LDR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+addr-ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb.st+addr-ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+addr-ldp

{
 int64_t y[2]={0,0};
 int64_t f=0;
 0:X1=y; 0:X2=f;
 1:X1=y; 1:X2=f;
}
 P0             | P1             ;
 MOV X9,#1      | LDR X0,[X2]    ;
 STP X9,X9,[X1] | EOR X3,X0,X0   ;
 DMB ST         | ADD X3,X3,X1   ;
 STR X9,[X2]    | LDP X4,X5,[X3] ;

exists (1:X0=1 /\ (1:X4=0 \/ 1:X5=0))
Generated assembler
EOF
cat MP+dmb.st+addr-ldp.t
$KIT_WRAP ./MP+dmb.st+addr-ldp.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+addr-ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+dmb.st+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb.st+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB LD      ;
 DMB ST      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.st+dmb.ld.t
$KIT_WRAP ./MP+dmb.st+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb.st+dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+dmb.st+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb.st+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+dsb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DSB ST      ;
 DMB ST      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.st+dsb.st.t
$KIT_WRAP ./MP+dmb.st+dsb.st.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+dsb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+dmb.st+stp-wb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb.st+stp-wb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+stp-wb

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y; 1:X3=z; 1:X6=x;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | STP X0,X0,[X3],#0 ;
 DMB ST      | SUB X7,X3,X3      ;
 STR X9,[X2] | LDR X5,[X6,X7]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.st+stp-wb.t
$KIT_WRAP ./MP+dmb.st+stp-wb.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+stp-wb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+wb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb.st+wb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sts

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB ST      ;
 DMB ST      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sts.t
$KIT_WRAP ./MP+dmb.sts.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dsb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.st+addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1                  ;
 MOV W0,#1   | LDR W0,[X3]         ;
 STR W0,[X1] | EOR W2,W0,W0        ;
 DSB ST      | LDR W4,[X1,W2,SXTW] ;
 MOV W2,#1   |                     ;
 STR W2,[X3] |                     ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+dsb.st+addr.t
$KIT_WRAP ./MP+dsb.st+addr.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.st+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.st+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dsb.st+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.st+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB LD      ;
 DSB ST      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dsb.st+dmb.ld.t
$KIT_WRAP ./MP+dsb.st+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.st+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.st+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dsb.st+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.st+dmb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB ST      ;
 DSB ST      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dsb.st+dmb.st.t
$KIT_WRAP ./MP+dsb.st+dmb.st.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.st+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.st+dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dsb.st+dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.st+dsb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DSB LD      ;
 DSB ST      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dsb.st+dsb.ld.t
$KIT_WRAP ./MP+dsb.st+dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.st+dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dsb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.st+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1] ;
 DSB ST      |             ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dsb.st+po.t
$KIT_WRAP ./MP+dsb.st+po.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/MP+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.sts

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DSB ST      ;
 DSB ST      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dsb.sts.t
$KIT_WRAP ./MP+dsb.sts.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/R+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dmb.st+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/R+dmb.st+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/R+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.st+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB ST      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.st+po.t
$KIT_WRAP ./R+dmb.st+po.exe -q $LITMUSOPTS || echo "KIT: R+dmb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/R+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dsb.st+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/R+dsb.st+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.st+dmb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DSB ST      | DMB ST      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dsb.st+dmb.st.t
$KIT_WRAP ./R+dsb.st+dmb.st.exe -q $LITMUSOPTS || echo "KIT: R+dsb.st+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/R+dsb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.st+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DSB ST      | DMB SY      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dsb.st+dmb.sy.t
$KIT_WRAP ./R+dsb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/R+dsb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.st+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DSB ST      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dsb.st+po.t
$KIT_WRAP ./R+dsb.st+po.exe -q $LITMUSOPTS || echo "KIT: R+dsb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/R+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+dmb.st+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/S+dmb.st+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+dmb.st+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/S+dmb.st+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+dsb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | DSB ST      ;
 DMB ST      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.st+dsb.st.t
$KIT_WRAP ./S+dmb.st+dsb.st.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+dsb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/S+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/S+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sts

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | DMB ST      ;
 DMB ST      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sts.t
$KIT_WRAP ./S+dmb.sts.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.st+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/S+dsb.st+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.st+data

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | EOR W2,W0,W0 ;
 DSB ST      | ADD W2,W2,#1 ;
 MOV W2,#1   | STR W2,[X1]  ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.st+data.t
$KIT_WRAP ./S+dsb.st+data.exe -q $LITMUSOPTS || echo "KIT: S+dsb.st+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.st+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/S+dsb.st+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.st+dmb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | DMB ST      ;
 DSB ST      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.st+dmb.st.t
$KIT_WRAP ./S+dsb.st+dmb.st.exe -q $LITMUSOPTS || echo "KIT: S+dsb.st+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/S+dsb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.st+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1   ;
 DSB ST      | STR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.st+po.t
$KIT_WRAP ./S+dsb.st+po.exe -q $LITMUSOPTS || echo "KIT: S+dsb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/S+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.sts

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | DSB ST      ;
 DSB ST      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.sts.t
$KIT_WRAP ./S+dsb.sts.exe -q $LITMUSOPTS || echo "KIT: S+dsb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CAS-rfi-LDAPR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+CAS-rfi-LDAPR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CAS-rfi-LDAPR-addr
"SB: CAS 0->1 on own location, re-read with LDAPR, then address-dependent LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W0,#0           | MOV W0,#0           ;
 MOV W1,#1           | MOV W1,#1           ;
 CAS W0,W1,[X2]      | CAS W0,W1,[X2]      ;
 LDAPR W5,[X2]       | LDAPR W5,[X2]       ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+CAS-rfi-LDAPR-addr.t
$KIT_WRAP ./SB+CAS-rfi-LDAPR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+CAS-rfi-LDAPR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CAS-rfi-LDAR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+CAS-rfi-LDAR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CAS-rfi-LDAR-addr
"SB: CAS 0->1 on own location, re-read with LDAR, then address-dependent LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W0,#0           | MOV W0,#0           ;
 MOV W1,#1           | MOV W1,#1           ;
 CAS W0,W1,[X2]      | CAS W0,W1,[X2]      ;
 LDAR W5,[X2]        | LDAR W5,[X2]        ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+CAS-rfi-LDAR-addr.t
$KIT_WRAP ./SB+CAS-rfi-LDAR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+CAS-rfi-LDAR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CAS-rfi-LDR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+CAS-rfi-LDR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CAS-rfi-LDR-addr
"SB: CAS 0->1 on own location, re-read with LDR, then address-dependent LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W0,#0           | MOV W0,#0           ;
 MOV W1,#1           | MOV W1,#1           ;
 CAS W0,W1,[X2]      | CAS W0,W1,[X2]      ;
 LDR W5,[X2]         | LDR W5,[X2]         ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+CAS-rfi-LDR-addr.t
$KIT_WRAP ./SB+CAS-rfi-LDR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+CAS-rfi-LDR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CASA-rfi-LDAPR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+CASA-rfi-LDAPR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CASA-rfi-LDAPR-addr
"SB: CASA 0->1 on own location, re-read with LDAPR, then address-dependent LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W0,#0           | MOV W0,#0           ;
 MOV W1,#1           | MOV W1,#1           ;
 CASA W0,W1,[X2]     | CASA W0,W1,[X2]     ;
 LDAPR W5,[X2]       | LDAPR W5,[X2]       ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+CASA-rfi-LDAPR-addr.t
$KIT_WRAP ./SB+CASA-rfi-LDAPR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+CASA-rfi-LDAPR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CASA-rfi-LDAR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+CASA-rfi-LDAR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CASA-rfi-LDAR-addr
"SB: CASA 0->1 on own location, re-read with LDAR, then address-dependent LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W0,#0           | MOV W0,#0           ;
 MOV W1,#1           | MOV W1,#1           ;
 CASA W0,W1,[X2]     | CASA W0,W1,[X2]     ;
 LDAR W5,[X2]        | LDAR W5,[X2]        ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+CASA-rfi-LDAR-addr.t
$KIT_WRAP ./SB+CASA-rfi-LDAR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+CASA-rfi-LDAR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CASA-rfi-LDR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+CASA-rfi-LDR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CASA-rfi-LDR-addr
"SB: CASA 0->1 on own location, re-read with LDR, then address-dependent LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W0,#0           | MOV W0,#0           ;
 MOV W1,#1           | MOV W1,#1           ;
 CASA W0,W1,[X2]     | CASA W0,W1,[X2]     ;
 LDR W5,[X2]         | LDR W5,[X2]         ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+CASA-rfi-LDR-addr.t
$KIT_WRAP ./SB+CASA-rfi-LDR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+CASA-rfi-LDR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CASAL-rfi-LDAPR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+CASAL-rfi-LDAPR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CASAL-rfi-LDAPR-addr
"SB: CASAL 0->1 on own location, re-read with LDAPR, then address-dependent LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W0,#0           | MOV W0,#0           ;
 MOV W1,#1           | MOV W1,#1           ;
 CASAL W0,W1,[X2]    | CASAL W0,W1,[X2]    ;
 LDAPR W5,[X2]       | LDAPR W5,[X2]       ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+CASAL-rfi-LDAPR-addr.t
$KIT_WRAP ./SB+CASAL-rfi-LDAPR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+CASAL-rfi-LDAPR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CASAL-rfi-LDAR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+CASAL-rfi-LDAR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CASAL-rfi-LDAR-addr
"SB: CASAL 0->1 on own location, re-read with LDAR, then address-dependent LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W0,#0           | MOV W0,#0           ;
 MOV W1,#1           | MOV W1,#1           ;
 CASAL W0,W1,[X2]    | CASAL W0,W1,[X2]    ;
 LDAR W5,[X2]        | LDAR W5,[X2]        ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+CASAL-rfi-LDAR-addr.t
$KIT_WRAP ./SB+CASAL-rfi-LDAR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+CASAL-rfi-LDAR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CASAL-rfi-LDR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+CASAL-rfi-LDR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CASAL-rfi-LDR-addr
"SB: CASAL 0->1 on own location, re-read with LDR, then address-dependent LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W0,#0           | MOV W0,#0           ;
 MOV W1,#1           | MOV W1,#1           ;
 CASAL W0,W1,[X2]    | CASAL W0,W1,[X2]    ;
 LDR W5,[X2]         | LDR W5,[X2]         ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+CASAL-rfi-LDR-addr.t
$KIT_WRAP ./SB+CASAL-rfi-LDR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+CASAL-rfi-LDR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CASL-rfi-LDAPR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+CASL-rfi-LDAPR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CASL-rfi-LDAPR-addr
"SB: CASL 0->1 on own location, re-read with LDAPR, then address-dependent LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W0,#0           | MOV W0,#0           ;
 MOV W1,#1           | MOV W1,#1           ;
 CASL W0,W1,[X2]     | CASL W0,W1,[X2]     ;
 LDAPR W5,[X2]       | LDAPR W5,[X2]       ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+CASL-rfi-LDAPR-addr.t
$KIT_WRAP ./SB+CASL-rfi-LDAPR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+CASL-rfi-LDAPR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CASL-rfi-LDAR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+CASL-rfi-LDAR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CASL-rfi-LDAR-addr
"SB: CASL 0->1 on own location, re-read with LDAR, then address-dependent LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W0,#0           | MOV W0,#0           ;
 MOV W1,#1           | MOV W1,#1           ;
 CASL W0,W1,[X2]     | CASL W0,W1,[X2]     ;
 LDAR W5,[X2]        | LDAR W5,[X2]        ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+CASL-rfi-LDAR-addr.t
$KIT_WRAP ./SB+CASL-rfi-LDAR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+CASL-rfi-LDAR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CASL-rfi-LDR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+CASL-rfi-LDR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CASL-rfi-LDR-addr
"SB: CASL 0->1 on own location, re-read with LDR, then address-dependent LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W0,#0           | MOV W0,#0           ;
 MOV W1,#1           | MOV W1,#1           ;
 CASL W0,W1,[X2]     | CASL W0,W1,[X2]     ;
 LDR W5,[X2]         | LDR W5,[X2]         ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+CASL-rfi-LDR-addr.t
$KIT_WRAP ./SB+CASL-rfi-LDR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+CASL-rfi-LDR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+XCL-rfi-LDAPR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+XCL-rfi-LDAPR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+XCL-rfi-LDAPR-addr

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W1,#1           | MOV W1,#1           ;
 LDXR W0,[X2]        | LDXR W0,[X2]        ;
 STXR W7,W1,[X2]     | STXR W7,W1,[X2]     ;
 LDAPR W5,[X2]       | LDAPR W5,[X2]       ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X7=0 /\ 1:X7=0 /\ 0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+XCL-rfi-LDAPR-addr.t
$KIT_WRAP ./SB+XCL-rfi-LDAPR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+XCL-rfi-LDAPR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+XCL-rfi-LDAR-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+XCL-rfi-LDAR-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+XCL-rfi-LDAR-addr

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0                  | P1                  ;
 MOV W1,#1           | MOV W1,#1           ;
 LDXR W0,[X2]        | LDXR W0,[X2]        ;
 STXR W7,W1,[X2]     | STXR W7,W1,[X2]     ;
 LDAR W5,[X2]        | LDAR W5,[X2]        ;
 EOR W6,W5,W5        | EOR W6,W5,W5        ;
 LDR W3,[X4,W6,SXTW] | LDR W3,[X4,W6,SXTW] ;

exists (0:X7=0 /\ 1:X7=0 /\ 0:X5=1 /\ 1:X5=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+XCL-rfi-LDAR-addr.t
$KIT_WRAP ./SB+XCL-rfi-LDAR-addr.exe -q $LITMUSOPTS || echo "KIT: SB+XCL-rfi-LDAR-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.st+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+dmb.st+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.st+dsb.st

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DMB ST      | DSB ST      ;
 LDR W3,[X2] | LDR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.st+dsb.st.t
$KIT_WRAP ./SB+dmb.st+dsb.st.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.st+dsb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.ld+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+dsb.ld+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.ld+dsb.st

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DSB LD      | DSB ST      ;
 LDR W3,[X2] | LDR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.ld+dsb.st.t
$KIT_WRAP ./SB+dsb.ld+dsb.st.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.ld+dsb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.st+dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+dsb.st+dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+dsb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+dsb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.st+po

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DSB ST      | LDR W3,[X1] ;
 LDR W3,[X2] |             ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.st+po.t
$KIT_WRAP ./SB+dsb.st+po.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/SB+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f WRC+dmb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/WRC+dmb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dmb.st+addr

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1                  | P2          ;
 LDR W1,[X0] | LDR W1,[X3]         | MOV W1,#1   ;
 DMB ST      | EOR W2,W1,W1        | STR W1,[X0] ;
 MOV W2,#1   | LDR W4,[X0,W2,SXTW] |             ;
 STR W2,[X3] |                     |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X4=0)
Generated assembler
EOF
cat WRC+dmb.st+addr.t
$KIT_WRAP ./WRC+dmb.st+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+dmb.st+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+dmb.st+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/WRC+dmb.st+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dmb.st+dmb.ld

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | LDR W1,[X3] | MOV W1,#1   ;
 DMB ST      | DMB LD      | STR W1,[X0] ;
 MOV W2,#1   | LDR W2,[X0] |             ;
 STR W2,[X3] |             |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+dmb.st+dmb.ld.t
$KIT_WRAP ./WRC+dmb.st+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: WRC+dmb.st+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/WRC+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dmb.st+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | LDR W1,[X3] | MOV W1,#1   ;
 DMB ST      | LDR W2,[X0] | STR W1,[X0] ;
 MOV W2,#1   |             |             ;
 STR W2,[X3] |             |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+dmb.st+po.t
$KIT_WRAP ./WRC+dmb.st+po.exe -q $LITMUSOPTS || echo "KIT: WRC+dmb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+dsb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/WRC+dsb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dsb.st+addr

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1                  | P2          ;
 LDR W1,[X0] | LDR W1,[X3]         | MOV W1,#1   ;
 DSB ST      | EOR W2,W1,W1        | STR W1,[X0] ;
 MOV W2,#1   | LDR W4,[X0,W2,SXTW] |             ;
 STR W2,[X3] |                     |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X4=0)
Generated assembler
EOF
cat WRC+dsb.st+addr.t
$KIT_WRAP ./WRC+dsb.st+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+dsb.st+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+dsb.st+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/WRC+dsb.st+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dsb.st+dmb.ld

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | LDR W1,[X3] | MOV W1,#1   ;
 DSB ST      | DMB LD      | STR W1,[X0] ;
 MOV W2,#1   | LDR W2,[X0] |             ;
 STR W2,[X3] |             |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+dsb.st+dmb.ld.t
$KIT_WRAP ./WRC+dsb.st+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: WRC+dsb.st+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+dsb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-views/WRC+dsb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dsb.st+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | LDR W1,[X3] | MOV W1,#1   ;
 DSB ST      | LDR W2,[X0] | STR W1,[X0] ;
 MOV W2,#1   |             |             ;
 STR W2,[X3] |             |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+dsb.st+po.t
$KIT_WRAP ./WRC+dsb.st+po.exe -q $LITMUSOPTS || echo "KIT: WRC+dsb.st+po.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/corpus_aarch64-views corpus/aarch64-views/2+2W+dmb.st+dsb.st.litmus corpus/aarch64-views/2+2W+dmb.st+po.litmus corpus/aarch64-views/2+2W+dmb.sts.litmus corpus/aarch64-views/2+2W+dsb.st+po.litmus corpus/aarch64-views/2+2W+dsb.sts.litmus corpus/aarch64-views/DSBST-leak.litmus corpus/aarch64-views/ISA2+dmb.st+dmb.st+addr.litmus corpus/aarch64-views/ISA2+dmb.st+dsb.st+addr.litmus corpus/aarch64-views/LB+datapair00.litmus corpus/aarch64-views/LB+datapair01+dmb.ld.litmus corpus/aarch64-views/LB+datapair01-post.litmus corpus/aarch64-views/LB+datapair01.litmus corpus/aarch64-views/LB+datapair10-post.litmus corpus/aarch64-views/LB+datapair10.litmus corpus/aarch64-views/LB+datapair11.litmus corpus/aarch64-views/LB+dmb.ld+dmb.st.litmus corpus/aarch64-views/LB+dmb.ld+dsb.st.litmus corpus/aarch64-views/LB+dmb.st+addr.litmus corpus/aarch64-views/LB+dmb.st+ctrl.litmus corpus/aarch64-views/LB+dmb.st+data.litmus corpus/aarch64-views/LB+dmb.st+dsb.ld.litmus corpus/aarch64-views/LB+dmb.st+dsb.st.litmus corpus/aarch64-views/LB+dmb.st+po.litmus corpus/aarch64-views/LB+dmb.st+popl.litmus corpus/aarch64-views/LB+dmb.sts.litmus corpus/aarch64-views/LB+dsb.ld+dsb.st.litmus corpus/aarch64-views/LB+dsb.st+addr.litmus corpus/aarch64-views/LB+dsb.st+ctrl.litmus corpus/aarch64-views/LB+dsb.st+data.litmus corpus/aarch64-views/LB+dsb.st+po.litmus corpus/aarch64-views/LB+dsb.st+popl.litmus corpus/aarch64-views/LB+dsb.sts.litmus corpus/aarch64-views/LB+pair-tworeads0.litmus corpus/aarch64-views/LB+pair-tworeads1.litmus corpus/aarch64-views/LB+stadd-dmb.ld+dmb.sy.litmus corpus/aarch64-views/MP+dmb+addr-CAS-rfi-LDAPR-addr.litmus corpus/aarch64-views/MP+dmb+addr-CAS-rfi-LDAR-addr.litmus corpus/aarch64-views/MP+dmb+addr-CAS-rfi-LDR-addr.litmus corpus/aarch64-views/MP+dmb+addr-XCL-rfi-LDAPR-addr.litmus corpus/aarch64-views/MP+dmb+addr-XCL-rfi-LDAR-addr.litmus corpus/aarch64-views/MP+dmb+addr-XCL-rfi-LDR-addr.litmus corpus/aarch64-views/MP+dmb.st+addr-ldp.litmus corpus/aarch64-views/MP+dmb.st+addr.litmus corpus/aarch64-views/MP+dmb.st+dmb.ld.litmus corpus/aarch64-views/MP+dmb.st+dsb.ld.litmus corpus/aarch64-views/MP+dmb.st+dsb.st.litmus corpus/aarch64-views/MP+dmb.st+po.litmus corpus/aarch64-views/MP+dmb.st+stp-wb.litmus corpus/aarch64-views/MP+dmb.st+wb.litmus corpus/aarch64-views/MP+dmb.sts.litmus corpus/aarch64-views/MP+dsb.st+addr.litmus corpus/aarch64-views/MP+dsb.st+dmb.ld.litmus corpus/aarch64-views/MP+dsb.st+dmb.st.litmus corpus/aarch64-views/MP+dsb.st+dsb.ld.litmus corpus/aarch64-views/MP+dsb.st+po.litmus corpus/aarch64-views/MP+dsb.sts.litmus corpus/aarch64-views/R+dmb.st+dmb.sy.litmus corpus/aarch64-views/R+dmb.st+dsb.st.litmus corpus/aarch64-views/R+dmb.st+po.litmus corpus/aarch64-views/R+dmb.sts.litmus corpus/aarch64-views/R+dsb.st+dmb.st.litmus corpus/aarch64-views/R+dsb.st+dmb.sy.litmus corpus/aarch64-views/R+dsb.st+po.litmus corpus/aarch64-views/R+dsb.sts.litmus corpus/aarch64-views/S+dmb.st+data.litmus corpus/aarch64-views/S+dmb.st+dsb.st.litmus corpus/aarch64-views/S+dmb.st+po.litmus corpus/aarch64-views/S+dmb.sts.litmus corpus/aarch64-views/S+dsb.st+data.litmus corpus/aarch64-views/S+dsb.st+dmb.st.litmus corpus/aarch64-views/S+dsb.st+po.litmus corpus/aarch64-views/S+dsb.sts.litmus corpus/aarch64-views/SB+CAS-rfi-LDAPR-addr.litmus corpus/aarch64-views/SB+CAS-rfi-LDAR-addr.litmus corpus/aarch64-views/SB+CAS-rfi-LDR-addr.litmus corpus/aarch64-views/SB+CASA-rfi-LDAPR-addr.litmus corpus/aarch64-views/SB+CASA-rfi-LDAR-addr.litmus corpus/aarch64-views/SB+CASA-rfi-LDR-addr.litmus corpus/aarch64-views/SB+CASAL-rfi-LDAPR-addr.litmus corpus/aarch64-views/SB+CASAL-rfi-LDAR-addr.litmus corpus/aarch64-views/SB+CASAL-rfi-LDR-addr.litmus corpus/aarch64-views/SB+CASL-rfi-LDAPR-addr.litmus corpus/aarch64-views/SB+CASL-rfi-LDAR-addr.litmus corpus/aarch64-views/SB+CASL-rfi-LDR-addr.litmus corpus/aarch64-views/SB+XCL-rfi-LDAPR-addr.litmus corpus/aarch64-views/SB+XCL-rfi-LDAR-addr.litmus corpus/aarch64-views/SB+dmb.st+dsb.st.litmus corpus/aarch64-views/SB+dsb.ld+dsb.st.litmus corpus/aarch64-views/SB+dsb.st+dsb.sy.litmus corpus/aarch64-views/SB+dsb.st+po.litmus corpus/aarch64-views/SB+dsb.sts.litmus corpus/aarch64-views/WRC+dmb.st+addr.litmus corpus/aarch64-views/WRC+dmb.st+dmb.ld.litmus corpus/aarch64-views/WRC+dmb.st+po.litmus corpus/aarch64-views/WRC+dsb.st+addr.litmus corpus/aarch64-views/WRC+dsb.st+dmb.ld.litmus corpus/aarch64-views/WRC+dsb.st+po.litmus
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
