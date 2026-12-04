#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+dmb.ld+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+dmb.ld+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.ld+dmb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB LD      | DMB ST      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.ld+dmb.st.t
$KIT_WRAP ./2+2W+dmb.ld+dmb.st.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.ld+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.ld+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB LD      | DMB SY      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.ld+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+dmb.ld+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.ld+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB LD      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.ld+po.t
$KIT_WRAP ./2+2W+dmb.ld+po.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.ld+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.ld+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+dmb.ld+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.ld+popl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | MOV W0,#2    ;
 STR W0,[X1] | STR W0,[X3]  ;
 DMB LD      | MOV W2,#1    ;
 MOV W2,#1   | STLR W2,[X1] ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.ld+popl.t
$KIT_WRAP ./2+2W+dmb.ld+popl.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.ld+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+dmb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.lds

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB LD      | DMB LD      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.lds.t
$KIT_WRAP ./2+2W+dmb.lds.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f 2+2W+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f 2+2W+dmb.st+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+dmb.st+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f 2+2W+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sy+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB SY      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.sy+po.t
$KIT_WRAP ./2+2W+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sy+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+dmb.sy+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f 2+2W+po+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+po+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+po+popl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | MOV W0,#2    ;
 STR W0,[X1] | STR W0,[X3]  ;
 MOV W2,#1   | MOV W2,#1    ;
 STR W2,[X3] | STLR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+po+popl.t
$KIT_WRAP ./2+2W+po+popl.exe -q $LITMUSOPTS || echo "KIT: 2+2W+po+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+popls.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W+popls.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f 2+2W.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/2+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W.t
$KIT_WRAP ./2+2W.exe -q $LITMUSOPTS || echo "KIT: 2+2W.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+addr+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/IRIW+addr+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+addr+po

{
 0:X0=x; 0:X4=y;
 1:X4=y;
 2:X0=x; 2:X4=y;
 3:X0=x;
}
 P0                  | P1          | P2          | P3          ;
 LDR W1,[X0]         | MOV W1,#1   | LDR W1,[X4] | MOV W1,#1   ;
 EOR W2,W1,W1        | STR W1,[X4] | LDR W2,[X0] | STR W1,[X0] ;
 LDR W3,[X4,W2,SXTW] |             |             |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X2=0)
Generated assembler
EOF
cat IRIW+addr+po.t
$KIT_WRAP ./IRIW+addr+po.exe -q $LITMUSOPTS || echo "KIT: IRIW+addr+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+addr+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/IRIW+addr+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+addr+poap

{
 0:X0=x; 0:X4=y;
 1:X4=y;
 2:X0=x; 2:X4=y;
 3:X0=x;
}
 P0                  | P1          | P2           | P3          ;
 LDR W1,[X0]         | MOV W1,#1   | LDAR W1,[X4] | MOV W1,#1   ;
 EOR W2,W1,W1        | STR W1,[X4] | LDR W2,[X0]  | STR W1,[X0] ;
 LDR W3,[X4,W2,SXTW] |             |              |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X2=0)
Generated assembler
EOF
cat IRIW+addr+poap.t
$KIT_WRAP ./IRIW+addr+poap.exe -q $LITMUSOPTS || echo "KIT: IRIW+addr+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+addrs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/IRIW+addrs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+addrs

{
 0:X0=x; 0:X4=y;
 1:X4=y;
 2:X0=x; 2:X4=y;
 3:X0=x;
}
 P0                  | P1          | P2                  | P3          ;
 LDR W1,[X0]         | MOV W1,#1   | LDR W1,[X4]         | MOV W1,#1   ;
 EOR W2,W1,W1        | STR W1,[X4] | EOR W2,W1,W1        | STR W1,[X0] ;
 LDR W3,[X4,W2,SXTW] |             | LDR W3,[X0,W2,SXTW] |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat IRIW+addrs.t
$KIT_WRAP ./IRIW+addrs.exe -q $LITMUSOPTS || echo "KIT: IRIW+addrs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/IRIW+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+dmb.sy+addr

{
 0:X0=x; 0:X2=y;
 1:X2=y;
 2:X0=x; 2:X2=y;
 3:X0=x;
}
 P0          | P1          | P2                  | P3          ;
 LDR W1,[X0] | MOV W1,#1   | LDR W1,[X2]         | MOV W1,#1   ;
 DMB SY      | STR W1,[X2] | EOR W3,W1,W1        | STR W1,[X0] ;
 LDR W3,[X2] |             | LDR W4,[X0,W3,SXTW] |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X4=0)
Generated assembler
EOF
cat IRIW+dmb.sy+addr.t
$KIT_WRAP ./IRIW+dmb.sy+addr.exe -q $LITMUSOPTS || echo "KIT: IRIW+dmb.sy+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/IRIW+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/IRIW+dmb.sy+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f IRIW+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/IRIW+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/IRIW+po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f IRIW+poaps.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/IRIW+poaps.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f IRIW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/IRIW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f ISA2+dmb.sy+data+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+dmb.sy+data+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.sy+data+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2                  ;
 MOV W0,#1   | LDR W0,[X3]  | LDR W0,[X4]         ;
 STR W0,[X1] | EOR W2,W0,W0 | EOR W2,W0,W0        ;
 DMB SY      | ADD W2,W2,#1 | LDR W5,[X1,W2,SXTW] ;
 MOV W2,#1   | STR W2,[X4]  |                     ;
 STR W2,[X3] |              |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+dmb.sy+data+addr.t
$KIT_WRAP ./ISA2+dmb.sy+data+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.sy+data+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.sy+data+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+dmb.sy+data+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.sy+data+po

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2          ;
 MOV W0,#1   | LDR W0,[X3]  | LDR W0,[X4] ;
 STR W0,[X1] | EOR W2,W0,W0 | LDR W2,[X1] ;
 DMB SY      | ADD W2,W2,#1 |             ;
 MOV W2,#1   | STR W2,[X4]  |             ;
 STR W2,[X3] |              |             ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+dmb.sy+data+po.t
$KIT_WRAP ./ISA2+dmb.sy+data+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.sy+data+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.sy+data+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+dmb.sy+data+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.sy+data+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2           ;
 MOV W0,#1   | LDR W0,[X3]  | LDAR W0,[X4] ;
 STR W0,[X1] | EOR W2,W0,W0 | LDR W2,[X1]  ;
 DMB SY      | ADD W2,W2,#1 |              ;
 MOV W2,#1   | STR W2,[X4]  |              ;
 STR W2,[X3] |              |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+dmb.sy+data+poap.t
$KIT_WRAP ./ISA2+dmb.sy+data+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.sy+data+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.sy+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+dmb.sy+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.sy+po+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1          | P2                  ;
 MOV W0,#1   | LDR W0,[X3] | LDR W0,[X4]         ;
 STR W0,[X1] | MOV W2,#1   | EOR W2,W0,W0        ;
 DMB SY      | STR W2,[X4] | LDR W5,[X1,W2,SXTW] ;
 MOV W2,#1   |             |                     ;
 STR W2,[X3] |             |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+dmb.sy+po+addr.t
$KIT_WRAP ./ISA2+dmb.sy+po+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.sy+po+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.sy+po+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+dmb.sy+po+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.sy+po+po

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W0,[X3] | LDR W0,[X4] ;
 STR W0,[X1] | MOV W2,#1   | LDR W2,[X1] ;
 DMB SY      | STR W2,[X4] |             ;
 MOV W2,#1   |             |             ;
 STR W2,[X3] |             |             ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+dmb.sy+po+po.t
$KIT_WRAP ./ISA2+dmb.sy+po+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.sy+po+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.sy+po+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+dmb.sy+po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.sy+po+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1          | P2           ;
 MOV W0,#1   | LDR W0,[X3] | LDAR W0,[X4] ;
 STR W0,[X1] | MOV W2,#1   | LDR W2,[X1]  ;
 DMB SY      | STR W2,[X4] |              ;
 MOV W2,#1   |             |              ;
 STR W2,[X3] |             |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+dmb.sy+po+poap.t
$KIT_WRAP ./ISA2+dmb.sy+po+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.sy+po+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.sy+poap+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+dmb.sy+poap+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.sy+poap+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2                  ;
 MOV W0,#1   | LDAR W0,[X3] | LDR W0,[X4]         ;
 STR W0,[X1] | MOV W2,#1    | EOR W2,W0,W0        ;
 DMB SY      | STR W2,[X4]  | LDR W5,[X1,W2,SXTW] ;
 MOV W2,#1   |              |                     ;
 STR W2,[X3] |              |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+dmb.sy+poap+addr.t
$KIT_WRAP ./ISA2+dmb.sy+poap+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.sy+poap+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.sy+poap+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+dmb.sy+poap+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.sy+poap+po

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2          ;
 MOV W0,#1   | LDAR W0,[X3] | LDR W0,[X4] ;
 STR W0,[X1] | MOV W2,#1    | LDR W2,[X1] ;
 DMB SY      | STR W2,[X4]  |             ;
 MOV W2,#1   |              |             ;
 STR W2,[X3] |              |             ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+dmb.sy+poap+po.t
$KIT_WRAP ./ISA2+dmb.sy+poap+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.sy+poap+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.sy+poap+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+dmb.sy+poap+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.sy+poap+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2           ;
 MOV W0,#1   | LDAR W0,[X3] | LDAR W0,[X4] ;
 STR W0,[X1] | MOV W2,#1    | LDR W2,[X1]  ;
 DMB SY      | STR W2,[X4]  |              ;
 MOV W2,#1   |              |              ;
 STR W2,[X3] |              |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+dmb.sy+poap+poap.t
$KIT_WRAP ./ISA2+dmb.sy+poap+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.sy+poap+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+data+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+po+data+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+data+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2                  ;
 MOV W0,#1   | LDR W0,[X3]  | LDR W0,[X4]         ;
 STR W0,[X1] | EOR W2,W0,W0 | EOR W2,W0,W0        ;
 MOV W2,#1   | ADD W2,W2,#1 | LDR W5,[X1,W2,SXTW] ;
 STR W2,[X3] | STR W2,[X4]  |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+po+data+addr.t
$KIT_WRAP ./ISA2+po+data+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+data+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+data+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+po+data+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+data+po

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2          ;
 MOV W0,#1   | LDR W0,[X3]  | LDR W0,[X4] ;
 STR W0,[X1] | EOR W2,W0,W0 | LDR W2,[X1] ;
 MOV W2,#1   | ADD W2,W2,#1 |             ;
 STR W2,[X3] | STR W2,[X4]  |             ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+po+data+po.t
$KIT_WRAP ./ISA2+po+data+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+data+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+data+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+po+data+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+data+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2           ;
 MOV W0,#1   | LDR W0,[X3]  | LDAR W0,[X4] ;
 STR W0,[X1] | EOR W2,W0,W0 | LDR W2,[X1]  ;
 MOV W2,#1   | ADD W2,W2,#1 |              ;
 STR W2,[X3] | STR W2,[X4]  |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+po+data+poap.t
$KIT_WRAP ./ISA2+po+data+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+data+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+po+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+po+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1          | P2                  ;
 MOV W0,#1   | LDR W0,[X3] | LDR W0,[X4]         ;
 STR W0,[X1] | MOV W2,#1   | EOR W2,W0,W0        ;
 MOV W2,#1   | STR W2,[X4] | LDR W5,[X1,W2,SXTW] ;
 STR W2,[X3] |             |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+po+po+addr.t
$KIT_WRAP ./ISA2+po+po+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+po+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+po+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+po+po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+po+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1          | P2           ;
 MOV W0,#1   | LDR W0,[X3] | LDAR W0,[X4] ;
 STR W0,[X1] | MOV W2,#1   | LDR W2,[X1]  ;
 MOV W2,#1   | STR W2,[X4] |              ;
 STR W2,[X3] |             |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+po+po+poap.t
$KIT_WRAP ./ISA2+po+po+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+po+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+poap+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+po+poap+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+poap+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2                  ;
 MOV W0,#1   | LDAR W0,[X3] | LDR W0,[X4]         ;
 STR W0,[X1] | MOV W2,#1    | EOR W2,W0,W0        ;
 MOV W2,#1   | STR W2,[X4]  | LDR W5,[X1,W2,SXTW] ;
 STR W2,[X3] |              |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+po+poap+addr.t
$KIT_WRAP ./ISA2+po+poap+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+poap+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+poap+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+po+poap+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+poap+po

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2          ;
 MOV W0,#1   | LDAR W0,[X3] | LDR W0,[X4] ;
 STR W0,[X1] | MOV W2,#1    | LDR W2,[X1] ;
 MOV W2,#1   | STR W2,[X4]  |             ;
 STR W2,[X3] |              |             ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+po+poap+po.t
$KIT_WRAP ./ISA2+po+poap+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+poap+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+poap+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+po+poap+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+poap+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2           ;
 MOV W0,#1   | LDAR W0,[X3] | LDAR W0,[X4] ;
 STR W0,[X1] | MOV W2,#1    | LDR W2,[X1]  ;
 MOV W2,#1   | STR W2,[X4]  |              ;
 STR W2,[X3] |              |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+po+poap+poap.t
$KIT_WRAP ./ISA2+po+poap+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+poap+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+data+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+popl+data+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+data+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1           | P2                  ;
 MOV W0,#1    | LDR W0,[X3]  | LDR W0,[X4]         ;
 STR W0,[X1]  | EOR W2,W0,W0 | EOR W2,W0,W0        ;
 MOV W2,#1    | ADD W2,W2,#1 | LDR W5,[X1,W2,SXTW] ;
 STLR W2,[X3] | STR W2,[X4]  |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+popl+data+addr.t
$KIT_WRAP ./ISA2+popl+data+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+data+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+data+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+popl+data+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+data+po

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1           | P2          ;
 MOV W0,#1    | LDR W0,[X3]  | LDR W0,[X4] ;
 STR W0,[X1]  | EOR W2,W0,W0 | LDR W2,[X1] ;
 MOV W2,#1    | ADD W2,W2,#1 |             ;
 STLR W2,[X3] | STR W2,[X4]  |             ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+popl+data+po.t
$KIT_WRAP ./ISA2+popl+data+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+data+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+data+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+popl+data+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+data+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1           | P2           ;
 MOV W0,#1    | LDR W0,[X3]  | LDAR W0,[X4] ;
 STR W0,[X1]  | EOR W2,W0,W0 | LDR W2,[X1]  ;
 MOV W2,#1    | ADD W2,W2,#1 |              ;
 STLR W2,[X3] | STR W2,[X4]  |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+popl+data+poap.t
$KIT_WRAP ./ISA2+popl+data+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+data+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+popl+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+po+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1          | P2                  ;
 MOV W0,#1    | LDR W0,[X3] | LDR W0,[X4]         ;
 STR W0,[X1]  | MOV W2,#1   | EOR W2,W0,W0        ;
 MOV W2,#1    | STR W2,[X4] | LDR W5,[X1,W2,SXTW] ;
 STLR W2,[X3] |             |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+popl+po+addr.t
$KIT_WRAP ./ISA2+popl+po+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+po+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+po+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+popl+po+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+po+po

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1          | P2          ;
 MOV W0,#1    | LDR W0,[X3] | LDR W0,[X4] ;
 STR W0,[X1]  | MOV W2,#1   | LDR W2,[X1] ;
 MOV W2,#1    | STR W2,[X4] |             ;
 STLR W2,[X3] |             |             ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+popl+po+po.t
$KIT_WRAP ./ISA2+popl+po+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+po+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+po+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+popl+po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+po+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1          | P2           ;
 MOV W0,#1    | LDR W0,[X3] | LDAR W0,[X4] ;
 STR W0,[X1]  | MOV W2,#1   | LDR W2,[X1]  ;
 MOV W2,#1    | STR W2,[X4] |              ;
 STLR W2,[X3] |             |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+popl+po+poap.t
$KIT_WRAP ./ISA2+popl+po+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+po+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+poap+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+popl+poap+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+poap+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1           | P2                  ;
 MOV W0,#1    | LDAR W0,[X3] | LDR W0,[X4]         ;
 STR W0,[X1]  | MOV W2,#1    | EOR W2,W0,W0        ;
 MOV W2,#1    | STR W2,[X4]  | LDR W5,[X1,W2,SXTW] ;
 STLR W2,[X3] |              |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+popl+poap+addr.t
$KIT_WRAP ./ISA2+popl+poap+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+poap+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+poap+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+popl+poap+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+poap+po

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1           | P2          ;
 MOV W0,#1    | LDAR W0,[X3] | LDR W0,[X4] ;
 STR W0,[X1]  | MOV W2,#1    | LDR W2,[X1] ;
 MOV W2,#1    | STR W2,[X4]  |             ;
 STLR W2,[X3] |              |             ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+popl+poap+po.t
$KIT_WRAP ./ISA2+popl+poap+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+poap+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+poap+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2+popl+poap+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+poap+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1           | P2           ;
 MOV W0,#1    | LDAR W0,[X3] | LDAR W0,[X4] ;
 STR W0,[X1]  | MOV W2,#1    | LDR W2,[X1]  ;
 MOV W2,#1    | STR W2,[X4]  |              ;
 STLR W2,[X3] |              |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+popl+poap+poap.t
$KIT_WRAP ./ISA2+popl+poap+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+poap+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/ISA2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W0,[X3] | LDR W0,[X4] ;
 STR W0,[X1] | MOV W2,#1   | LDR W2,[X1] ;
 MOV W2,#1   | STR W2,[X4] |             ;
 STR W2,[X3] |             |             ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2.t
$KIT_WRAP ./ISA2.exe -q $LITMUSOPTS || echo "KIT: ISA2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+addr+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr+ctrl

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
}
 P0                  | P1           ;
 LDR W1,[X0]         | LDR W1,[X4]  ;
 EOR W2,W1,W1        | CBNZ W1,LC00 ;
 MOV W3,#1           | LC00:        ;
 STR W3,[X4,W2,SXTW] | MOV W2,#1    ;
                     | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+addr+ctrl.t
$KIT_WRAP ./LB+addr+ctrl.exe -q $LITMUSOPTS || echo "KIT: LB+addr+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+addr+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr+data

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
}
 P0                  | P1           ;
 LDR W1,[X0]         | LDR W1,[X4]  ;
 EOR W2,W1,W1        | EOR W2,W1,W1 ;
 MOV W3,#1           | ADD W2,W2,#1 ;
 STR W3,[X4,W2,SXTW] | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+addr+data.t
$KIT_WRAP ./LB+addr+data.exe -q $LITMUSOPTS || echo "KIT: LB+addr+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+addr+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr+po

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
}
 P0                  | P1          ;
 LDR W1,[X0]         | LDR W1,[X4] ;
 EOR W2,W1,W1        | MOV W2,#1   ;
 MOV W3,#1           | STR W2,[X0] ;
 STR W3,[X4,W2,SXTW] |             ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+addr+po.t
$KIT_WRAP ./LB+addr+po.exe -q $LITMUSOPTS || echo "KIT: LB+addr+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+addr+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr+poal

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
}
 P0                  | P1           ;
 LDR W1,[X0]         | LDAR W1,[X4] ;
 EOR W2,W1,W1        | MOV W2,#1    ;
 MOV W3,#1           | STLR W2,[X0] ;
 STR W3,[X4,W2,SXTW] |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+addr+poal.t
$KIT_WRAP ./LB+addr+poal.exe -q $LITMUSOPTS || echo "KIT: LB+addr+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+addr+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr+poap

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
}
 P0                  | P1           ;
 LDR W1,[X0]         | LDAR W1,[X4] ;
 EOR W2,W1,W1        | MOV W2,#1    ;
 MOV W3,#1           | STR W2,[X0]  ;
 STR W3,[X4,W2,SXTW] |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+addr+poap.t
$KIT_WRAP ./LB+addr+poap.exe -q $LITMUSOPTS || echo "KIT: LB+addr+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+addr+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr+popl

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
}
 P0                  | P1           ;
 LDR W1,[X0]         | LDR W1,[X4]  ;
 EOR W2,W1,W1        | MOV W2,#1    ;
 MOV W3,#1           | STLR W2,[X0] ;
 STR W3,[X4,W2,SXTW] |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+addr+popl.t
$KIT_WRAP ./LB+addr+popl.exe -q $LITMUSOPTS || echo "KIT: LB+addr+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addrs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+addrs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addrs

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
}
 P0                  | P1                  ;
 LDR W1,[X0]         | LDR W1,[X4]         ;
 EOR W2,W1,W1        | EOR W2,W1,W1        ;
 MOV W3,#1           | MOV W3,#1           ;
 STR W3,[X4,W2,SXTW] | STR W3,[X0,W2,SXTW] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+addrs.t
$KIT_WRAP ./LB+addrs.exe -q $LITMUSOPTS || echo "KIT: LB+addrs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+ctrl+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1          ;
 LDR W1,[X0]  | LDR W1,[X3] ;
 CBNZ W1,LC00 | MOV W2,#1   ;
 LC00:        | STR W2,[X0] ;
 MOV W2,#1    |             ;
 STR W2,[X3]  |             ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+ctrl+po.t
$KIT_WRAP ./LB+ctrl+po.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+ctrl+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl+poal

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDAR W1,[X3] ;
 CBNZ W1,LC00 | MOV W2,#1    ;
 LC00:        | STLR W2,[X0] ;
 MOV W2,#1    |              ;
 STR W2,[X3]  |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+ctrl+poal.t
$KIT_WRAP ./LB+ctrl+poal.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+ctrl+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl+poap

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDAR W1,[X3] ;
 CBNZ W1,LC00 | MOV W2,#1    ;
 LC00:        | STR W2,[X0]  ;
 MOV W2,#1    |              ;
 STR W2,[X3]  |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+ctrl+poap.t
$KIT_WRAP ./LB+ctrl+poap.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+ctrl+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl+popl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDR W1,[X3]  ;
 CBNZ W1,LC00 | MOV W2,#1    ;
 LC00:        | STLR W2,[X0] ;
 MOV W2,#1    |              ;
 STR W2,[X3]  |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+ctrl+popl.t
$KIT_WRAP ./LB+ctrl+popl.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrls.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+ctrls.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrls

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDR W1,[X3]  ;
 CBNZ W1,LC00 | CBNZ W1,LC01 ;
 LC00:        | LC01:        ;
 MOV W2,#1    | MOV W2,#1    ;
 STR W2,[X3]  | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+ctrls.t
$KIT_WRAP ./LB+ctrls.exe -q $LITMUSOPTS || echo "KIT: LB+ctrls.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+data+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data+ctrl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDR W1,[X3]  ;
 EOR W2,W1,W1 | CBNZ W1,LC00 ;
 ADD W2,W2,#1 | LC00:        ;
 STR W2,[X3]  | MOV W2,#1    ;
              | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+data+ctrl.t
$KIT_WRAP ./LB+data+ctrl.exe -q $LITMUSOPTS || echo "KIT: LB+data+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+data+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1          ;
 LDR W1,[X0]  | LDR W1,[X3] ;
 EOR W2,W1,W1 | MOV W2,#1   ;
 ADD W2,W2,#1 | STR W2,[X0] ;
 STR W2,[X3]  |             ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+data+po.t
$KIT_WRAP ./LB+data+po.exe -q $LITMUSOPTS || echo "KIT: LB+data+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+data+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data+poal

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDAR W1,[X3] ;
 EOR W2,W1,W1 | MOV W2,#1    ;
 ADD W2,W2,#1 | STLR W2,[X0] ;
 STR W2,[X3]  |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+data+poal.t
$KIT_WRAP ./LB+data+poal.exe -q $LITMUSOPTS || echo "KIT: LB+data+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+data+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data+poap

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDAR W1,[X3] ;
 EOR W2,W1,W1 | MOV W2,#1    ;
 ADD W2,W2,#1 | STR W2,[X0]  ;
 STR W2,[X3]  |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+data+poap.t
$KIT_WRAP ./LB+data+poap.exe -q $LITMUSOPTS || echo "KIT: LB+data+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+data+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data+popl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDR W1,[X3]  ;
 EOR W2,W1,W1 | MOV W2,#1    ;
 ADD W2,W2,#1 | STLR W2,[X0] ;
 STR W2,[X3]  |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+data+popl.t
$KIT_WRAP ./LB+data+popl.exe -q $LITMUSOPTS || echo "KIT: LB+data+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+datas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+datas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+datas

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDR W1,[X3]  ;
 EOR W2,W1,W1 | EOR W2,W1,W1 ;
 ADD W2,W2,#1 | ADD W2,W2,#1 ;
 STR W2,[X3]  | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+datas.t
$KIT_WRAP ./LB+datas.exe -q $LITMUSOPTS || echo "KIT: LB+datas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.ld+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.ld+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.ld+addr

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1                  ;
 LDR W1,[X0] | LDR W1,[X3]         ;
 DMB LD      | EOR W2,W1,W1        ;
 MOV W2,#1   | MOV W4,#1           ;
 STR W2,[X3] | STR W4,[X0,W2,SXTW] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.ld+addr.t
$KIT_WRAP ./LB+dmb.ld+addr.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.ld+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.ld+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.ld+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.ld+ctrl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 DMB LD      | CBNZ W1,LC00 ;
 MOV W2,#1   | LC00:        ;
 STR W2,[X3] | MOV W2,#1    ;
             | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.ld+ctrl.t
$KIT_WRAP ./LB+dmb.ld+ctrl.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.ld+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.ld+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.ld+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.ld+data

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 DMB LD      | EOR W2,W1,W1 ;
 MOV W2,#1   | ADD W2,W2,#1 ;
 STR W2,[X3] | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.ld+data.t
$KIT_WRAP ./LB+dmb.ld+data.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.ld+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.ld+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DMB LD      | DMB SY      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.ld+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.ld+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.ld+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DMB LD      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X0] ;
 STR W2,[X3] |             ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.ld+po.t
$KIT_WRAP ./LB+dmb.ld+po.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.ld+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.ld+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.ld+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.ld+poal

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDAR W1,[X3] ;
 DMB LD      | MOV W2,#1    ;
 MOV W2,#1   | STLR W2,[X0] ;
 STR W2,[X3] |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.ld+poal.t
$KIT_WRAP ./LB+dmb.ld+poal.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.ld+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.ld+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.ld+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.ld+poap

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDAR W1,[X3] ;
 DMB LD      | MOV W2,#1    ;
 MOV W2,#1   | STR W2,[X0]  ;
 STR W2,[X3] |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.ld+poap.t
$KIT_WRAP ./LB+dmb.ld+poap.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.ld+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.ld+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.ld+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.ld+popl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 DMB LD      | MOV W2,#1    ;
 MOV W2,#1   | STLR W2,[X0] ;
 STR W2,[X3] |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.ld+popl.t
$KIT_WRAP ./LB+dmb.ld+popl.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.ld+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.lds

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DMB LD      | DMB LD      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.lds.t
$KIT_WRAP ./LB+dmb.lds.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+addr

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1                  ;
 LDR W1,[X0] | LDR W1,[X3]         ;
 DMB SY      | EOR W2,W1,W1        ;
 MOV W2,#1   | MOV W4,#1           ;
 STR W2,[X3] | STR W4,[X0,W2,SXTW] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+addr.t
$KIT_WRAP ./LB+dmb.sy+addr.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.sy+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+ctrl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 DMB SY      | CBNZ W1,LC00 ;
 MOV W2,#1   | LC00:        ;
 STR W2,[X3] | MOV W2,#1    ;
             | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+ctrl.t
$KIT_WRAP ./LB+dmb.sy+ctrl.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.sy+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+data

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 DMB SY      | EOR W2,W1,W1 ;
 MOV W2,#1   | ADD W2,W2,#1 ;
 STR W2,[X3] | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+data.t
$KIT_WRAP ./LB+dmb.sy+data.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DMB SY      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X0] ;
 STR W2,[X3] |             ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+po.t
$KIT_WRAP ./LB+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.sy+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+poal

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDAR W1,[X3] ;
 DMB SY      | MOV W2,#1    ;
 MOV W2,#1   | STLR W2,[X0] ;
 STR W2,[X3] |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+poal.t
$KIT_WRAP ./LB+dmb.sy+poal.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.sy+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+poap

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDAR W1,[X3] ;
 DMB SY      | MOV W2,#1    ;
 MOV W2,#1   | STR W2,[X0]  ;
 STR W2,[X3] |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+poap.t
$KIT_WRAP ./LB+dmb.sy+poap.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.sy+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+popl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 DMB SY      | MOV W2,#1    ;
 MOV W2,#1   | STLR W2,[X0] ;
 STR W2,[X3] |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+popl.t
$KIT_WRAP ./LB+dmb.sy+popl.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sys

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DMB SY      | DMB SY      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sys.t
$KIT_WRAP ./LB+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+po+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+po+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+po+poal

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDAR W1,[X3] ;
 MOV W2,#1   | MOV W2,#1    ;
 STR W2,[X3] | STLR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+po+poal.t
$KIT_WRAP ./LB+po+poal.exe -q $LITMUSOPTS || echo "KIT: LB+po+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+po+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+po+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f LB+poals.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+poals.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+poals

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDAR W1,[X0] | LDAR W1,[X3] ;
 MOV W2,#1    | MOV W2,#1    ;
 STLR W2,[X3] | STLR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+poals.t
$KIT_WRAP ./LB+poals.exe -q $LITMUSOPTS || echo "KIT: LB+poals.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+poap+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+poap+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+poap+poal

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDAR W1,[X0] | LDAR W1,[X3] ;
 MOV W2,#1    | MOV W2,#1    ;
 STR W2,[X3]  | STLR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+poap+poal.t
$KIT_WRAP ./LB+poap+poal.exe -q $LITMUSOPTS || echo "KIT: LB+poap+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+poaps.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+poaps.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f LB+popl+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+popl+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+popl+poal

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDAR W1,[X3] ;
 MOV W2,#1    | MOV W2,#1    ;
 STLR W2,[X3] | STLR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+popl+poal.t
$KIT_WRAP ./LB+popl+poal.exe -q $LITMUSOPTS || echo "KIT: LB+popl+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+popl+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+popl+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f LB+popls.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+popls.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f LB+rel+ctrl+ctrl+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+rel+ctrl+ctrl+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+rel+ctrl+ctrl+popl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDR W1,[X3]  ;
 CBNZ W1,LC00 | MOV W2,#1    ;
 LC00:        | STLR W2,[X0] ;
 MOV W2,#1    |              ;
 STR W2,[X3]  |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+rel+ctrl+ctrl+popl.t
$KIT_WRAP ./LB+rel+ctrl+ctrl+popl.exe -q $LITMUSOPTS || echo "KIT: LB+rel+ctrl+ctrl+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+rel+ctrl+ctrls.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+rel+ctrl+ctrls.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+rel+ctrl+ctrls

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDR W1,[X3]  ;
 CBNZ W1,LC00 | CBNZ W1,LC01 ;
 LC00:        | LC01:        ;
 MOV W2,#1    | MOV W2,#1    ;
 STR W2,[X3]  | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+rel+ctrl+ctrls.t
$KIT_WRAP ./LB+rel+ctrl+ctrls.exe -q $LITMUSOPTS || echo "KIT: LB+rel+ctrl+ctrls.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+rel+ctrl+popls.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB+rel+ctrl+popls.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+rel+ctrl+popls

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
cat LB+rel+ctrl+popls.t
$KIT_WRAP ./LB+rel+ctrl+popls.exe -q $LITMUSOPTS || echo "KIT: LB+rel+ctrl+popls.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/LB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+dmb.ld+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.ld+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ld+addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1                  ;
 MOV W0,#1   | LDR W0,[X3]         ;
 STR W0,[X1] | EOR W2,W0,W0        ;
 DMB LD      | LDR W4,[X1,W2,SXTW] ;
 MOV W2,#1   |                     ;
 STR W2,[X3] |                     ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+dmb.ld+addr.t
$KIT_WRAP ./MP+dmb.ld+addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ld+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ld+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.ld+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ld+ctrl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W0,[X3]  ;
 STR W0,[X1] | CBNZ W0,LC00 ;
 DMB LD      | LC00:        ;
 MOV W2,#1   | LDR W2,[X1]  ;
 STR W2,[X3] |              ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.ld+ctrl.t
$KIT_WRAP ./MP+dmb.ld+ctrl.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ld+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ld+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.ld+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ld+ctrlisb

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W0,[X3]  ;
 STR W0,[X1] | CBNZ W0,LC00 ;
 DMB LD      | LC00:        ;
 MOV W2,#1   | ISB          ;
 STR W2,[X3] | LDR W2,[X1]  ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.ld+ctrlisb.t
$KIT_WRAP ./MP+dmb.ld+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ld+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ld+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.ld+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ld+dmb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB ST      ;
 DMB LD      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.ld+dmb.st.t
$KIT_WRAP ./MP+dmb.ld+dmb.st.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ld+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ld+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB SY      ;
 DMB LD      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.ld+dmb.sy.t
$KIT_WRAP ./MP+dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ld+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.ld+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ld+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1] ;
 DMB LD      |             ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.ld+po.t
$KIT_WRAP ./MP+dmb.ld+po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ld+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ld+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.ld+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ld+poap

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | LDAR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1]  ;
 DMB LD      |              ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.ld+poap.t
$KIT_WRAP ./MP+dmb.ld+poap.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ld+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ld+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.ld+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ld+poqp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | LDAPR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1]   ;
 DMB LD      |               ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.ld+poqp.t
$KIT_WRAP ./MP+dmb.ld+poqp.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ld+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.lds

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB LD      ;
 DMB LD      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.lds.t
$KIT_WRAP ./MP+dmb.lds.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+dmb.st+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.st+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+ctrl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W0,[X3]  ;
 STR W0,[X1] | CBNZ W0,LC00 ;
 DMB ST      | LC00:        ;
 MOV W2,#1   | LDR W2,[X1]  ;
 STR W2,[X3] |              ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.st+ctrl.t
$KIT_WRAP ./MP+dmb.st+ctrl.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.st+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+ctrlisb

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W0,[X3]  ;
 STR W0,[X1] | CBNZ W0,LC00 ;
 DMB ST      | LC00:        ;
 MOV W2,#1   | ISB          ;
 STR W2,[X3] | LDR W2,[X1]  ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.st+ctrlisb.t
$KIT_WRAP ./MP+dmb.st+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.st+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB SY      ;
 DMB ST      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.st+dmb.sy.t
$KIT_WRAP ./MP+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.st+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.st+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+dmb.sy+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.sy+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ctrl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W0,[X3]  ;
 STR W0,[X1] | CBNZ W0,LC00 ;
 DMB SY      | LC00:        ;
 MOV W2,#1   | LDR W2,[X1]  ;
 STR W2,[X3] |              ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+ctrl.t
$KIT_WRAP ./MP+dmb.sy+ctrl.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.sy+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ctrlisb

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W0,[X3]  ;
 STR W0,[X1] | CBNZ W0,LC00 ;
 DMB SY      | LC00:        ;
 MOV W2,#1   | ISB          ;
 STR W2,[X3] | LDR W2,[X1]  ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+ctrlisb.t
$KIT_WRAP ./MP+dmb.sy+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.sy+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB LD      ;
 DMB SY      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.sy+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB ST      ;
 DMB SY      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.st.t
$KIT_WRAP ./MP+dmb.sy+dmb.st.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.sy+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.sy+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sys

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB SY      ;
 DMB SY      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sys.t
$KIT_WRAP ./MP+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+po+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+po+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+ctrl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W0,[X3]  ;
 STR W0,[X1] | CBNZ W0,LC00 ;
 MOV W2,#1   | LC00:        ;
 STR W2,[X3] | LDR W2,[X1]  ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+po+ctrl.t
$KIT_WRAP ./MP+po+ctrl.exe -q $LITMUSOPTS || echo "KIT: MP+po+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+po+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+ctrlisb

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W0,[X3]  ;
 STR W0,[X1] | CBNZ W0,LC00 ;
 MOV W2,#1   | LC00:        ;
 STR W2,[X3] | ISB          ;
             | LDR W2,[X1]  ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+po+ctrlisb.t
$KIT_WRAP ./MP+po+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: MP+po+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+po+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB LD      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+po+dmb.ld.t
$KIT_WRAP ./MP+po+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+po+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+po+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+dmb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB ST      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+po+dmb.st.t
$KIT_WRAP ./MP+po+dmb.st.exe -q $LITMUSOPTS || echo "KIT: MP+po+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DMB SY      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+po+dmb.sy.t
$KIT_WRAP ./MP+po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+po+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+popl+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+popl+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+popl+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+ctrl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#1    | LDR W0,[X3]  ;
 STR W0,[X1]  | CBNZ W0,LC00 ;
 MOV W2,#1    | LC00:        ;
 STLR W2,[X3] | LDR W2,[X1]  ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+popl+ctrl.t
$KIT_WRAP ./MP+popl+ctrl.exe -q $LITMUSOPTS || echo "KIT: MP+popl+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+popl+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+ctrlisb

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#1    | LDR W0,[X3]  ;
 STR W0,[X1]  | CBNZ W0,LC00 ;
 MOV W2,#1    | LC00:        ;
 STLR W2,[X3] | ISB          ;
              | LDR W2,[X1]  ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+popl+ctrlisb.t
$KIT_WRAP ./MP+popl+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: MP+popl+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+popl+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 MOV W0,#1    | LDR W0,[X3] ;
 STR W0,[X1]  | DMB LD      ;
 MOV W2,#1    | LDR W2,[X1] ;
 STLR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+popl+dmb.ld.t
$KIT_WRAP ./MP+popl+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+popl+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+popl+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+dmb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 MOV W0,#1    | LDR W0,[X3] ;
 STR W0,[X1]  | DMB ST      ;
 MOV W2,#1    | LDR W2,[X1] ;
 STLR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+popl+dmb.st.t
$KIT_WRAP ./MP+popl+dmb.st.exe -q $LITMUSOPTS || echo "KIT: MP+popl+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 MOV W0,#1    | LDR W0,[X3] ;
 STR W0,[X1]  | DMB SY      ;
 MOV W2,#1    | LDR W2,[X1] ;
 STLR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+popl+dmb.sy.t
$KIT_WRAP ./MP+popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+popl+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+popl+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP+popl+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dmb.ld+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.ld+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ld+dmb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB LD      | DMB ST      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.ld+dmb.st.t
$KIT_WRAP ./R+dmb.ld+dmb.st.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ld+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ld+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB LD      | DMB SY      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.ld+dmb.sy.t
$KIT_WRAP ./R+dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ld+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.ld+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ld+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB LD      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.ld+po.t
$KIT_WRAP ./R+dmb.ld+po.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ld+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ld+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.ld+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ld+pola

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STLR W0,[X3] ;
 DMB LD      | LDAR W2,[X1] ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.ld+pola.t
$KIT_WRAP ./R+dmb.ld+pola.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ld+pola.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ld+polp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.ld+polp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ld+polp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STLR W0,[X3] ;
 DMB LD      | LDR W2,[X1]  ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.ld+polp.t
$KIT_WRAP ./R+dmb.ld+polp.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ld+polp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ld+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.ld+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ld+polq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STLR W0,[X3]  ;
 DMB LD      | LDAPR W2,[X1] ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.ld+polq.t
$KIT_WRAP ./R+dmb.ld+polq.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ld+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ld+popa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.ld+popa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ld+popa

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STR W0,[X3]  ;
 DMB LD      | LDAR W2,[X1] ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.ld+popa.t
$KIT_WRAP ./R+dmb.ld+popa.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ld+popa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.lds

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB LD      | DMB LD      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.lds.t
$KIT_WRAP ./R+dmb.lds.exe -q $LITMUSOPTS || echo "KIT: R+dmb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.st+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.st+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.st+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB ST      | DMB LD      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.st+dmb.ld.t
$KIT_WRAP ./R+dmb.st+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.st+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dmb.st+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.st+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dmb.st+polp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.st+polp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.st+polp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STLR W0,[X3] ;
 DMB ST      | LDR W2,[X1]  ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.st+polp.t
$KIT_WRAP ./R+dmb.st+polp.exe -q $LITMUSOPTS || echo "KIT: R+dmb.st+polp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.st+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.st+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dmb.st+popa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.st+popa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.st+popa

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STR W0,[X3]  ;
 DMB ST      | LDAR W2,[X1] ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.st+popa.t
$KIT_WRAP ./R+dmb.st+popa.exe -q $LITMUSOPTS || echo "KIT: R+dmb.st+popa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dmb.sy+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.sy+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB SY      | DMB LD      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.ld.t
$KIT_WRAP ./R+dmb.sy+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.sy+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB SY      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.sy+po.t
$KIT_WRAP ./R+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.sy+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dmb.sy+polp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.sy+polp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+polp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STLR W0,[X3] ;
 DMB SY      | LDR W2,[X1]  ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.sy+polp.t
$KIT_WRAP ./R+dmb.sy+polp.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+polp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.sy+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dmb.sy+popa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.sy+popa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+popa

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STR W0,[X3]  ;
 DMB SY      | LDAR W2,[X1] ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.sy+popa.t
$KIT_WRAP ./R+dmb.sy+popa.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+popa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+po+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+po+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+po+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 MOV W2,#1   | DMB LD      ;
 STR W2,[X3] | LDR W2,[X1] ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+po+dmb.ld.t
$KIT_WRAP ./R+po+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: R+po+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+po+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+po+dmb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 MOV W2,#1   | DMB ST      ;
 STR W2,[X3] | LDR W2,[X1] ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+po+dmb.st.t
$KIT_WRAP ./R+po+dmb.st.exe -q $LITMUSOPTS || echo "KIT: R+po+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+po+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 MOV W2,#1   | DMB SY      ;
 STR W2,[X3] | LDR W2,[X1] ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+po+dmb.sy.t
$KIT_WRAP ./R+po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+po+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+po+pola

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STLR W0,[X3] ;
 MOV W2,#1   | LDAR W2,[X1] ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+po+pola.t
$KIT_WRAP ./R+po+pola.exe -q $LITMUSOPTS || echo "KIT: R+po+pola.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+polp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+po+polp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+po+polp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STLR W0,[X3] ;
 MOV W2,#1   | LDR W2,[X1]  ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+po+polp.t
$KIT_WRAP ./R+po+polp.exe -q $LITMUSOPTS || echo "KIT: R+po+polp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+po+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+po+polq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STLR W0,[X3]  ;
 MOV W2,#1   | LDAPR W2,[X1] ;
 STR W2,[X3] |               ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+po+polq.t
$KIT_WRAP ./R+po+polq.exe -q $LITMUSOPTS || echo "KIT: R+po+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+popa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+po+popa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+po+popa

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STR W0,[X3]  ;
 MOV W2,#1   | LDAR W2,[X1] ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+po+popa.t
$KIT_WRAP ./R+po+popa.exe -q $LITMUSOPTS || echo "KIT: R+po+popa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+popl+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+popl+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+popl+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 MOV W0,#1    | MOV W0,#2   ;
 STR W0,[X1]  | STR W0,[X3] ;
 MOV W2,#1    | DMB LD      ;
 STLR W2,[X3] | LDR W2,[X1] ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+popl+dmb.ld.t
$KIT_WRAP ./R+popl+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: R+popl+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+popl+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+popl+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+popl+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+popl+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+popl+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 MOV W0,#1    | MOV W0,#2   ;
 STR W0,[X1]  | STR W0,[X3] ;
 MOV W2,#1    | LDR W2,[X1] ;
 STLR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+popl+po.t
$KIT_WRAP ./R+popl+po.exe -q $LITMUSOPTS || echo "KIT: R+popl+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+popl+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+popl+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+popl+polp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+popl+polp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+popl+polp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#1    | MOV W0,#2    ;
 STR W0,[X1]  | STLR W0,[X3] ;
 MOV W2,#1    | LDR W2,[X1]  ;
 STLR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+popl+polp.t
$KIT_WRAP ./R+popl+polp.exe -q $LITMUSOPTS || echo "KIT: R+popl+polp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+popl+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+popl+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+popl+popa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R+popl+popa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+popl+popa

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#1    | MOV W0,#2    ;
 STR W0,[X1]  | STR W0,[X3]  ;
 MOV W2,#1    | LDAR W2,[X1] ;
 STLR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+popl+popa.t
$KIT_WRAP ./R+popl+popa.exe -q $LITMUSOPTS || echo "KIT: R+popl+popa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/R.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R.t
$KIT_WRAP ./R.exe -q $LITMUSOPTS || echo "KIT: R.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+addr+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/RWC+addr+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 RWC+addr+dmb.sy

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
 2:X0=x;
}
 P0                  | P1          | P2          ;
 LDR W1,[X0]         | MOV W1,#1   | MOV W1,#1   ;
 EOR W2,W1,W1        | STR W1,[X4] | STR W1,[X0] ;
 LDR W3,[X4,W2,SXTW] | DMB SY      |             ;
                     | LDR W2,[X0] |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 1:X2=0)
Generated assembler
EOF
cat RWC+addr+dmb.sy.t
$KIT_WRAP ./RWC+addr+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: RWC+addr+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+addr+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/RWC+addr+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 RWC+addr+po

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
 2:X0=x;
}
 P0                  | P1          | P2          ;
 LDR W1,[X0]         | MOV W1,#1   | MOV W1,#1   ;
 EOR W2,W1,W1        | STR W1,[X4] | STR W1,[X0] ;
 LDR W3,[X4,W2,SXTW] | LDR W2,[X0] |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 1:X2=0)
Generated assembler
EOF
cat RWC+addr+po.t
$KIT_WRAP ./RWC+addr+po.exe -q $LITMUSOPTS || echo "KIT: RWC+addr+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/RWC+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 RWC+dmb.sy+po

{
 0:X0=x; 0:X2=y;
 1:X0=x; 1:X2=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | MOV W1,#1   | MOV W1,#1   ;
 DMB SY      | STR W1,[X2] | STR W1,[X0] ;
 LDR W3,[X2] | LDR W3,[X0] |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat RWC+dmb.sy+po.t
$KIT_WRAP ./RWC+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: RWC+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/RWC+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 RWC+dmb.sys

{
 0:X0=x; 0:X2=y;
 1:X0=x; 1:X2=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | MOV W1,#1   | MOV W1,#1   ;
 DMB SY      | STR W1,[X2] | STR W1,[X0] ;
 LDR W3,[X2] | DMB SY      |             ;
             | LDR W3,[X0] |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat RWC+dmb.sys.t
$KIT_WRAP ./RWC+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: RWC+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/RWC+po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 RWC+po+dmb.sy

{
 0:X0=x; 0:X2=y;
 1:X0=x; 1:X2=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | MOV W1,#1   | MOV W1,#1   ;
 LDR W3,[X2] | STR W1,[X2] | STR W1,[X0] ;
             | DMB SY      |             ;
             | LDR W3,[X0] |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat RWC+po+dmb.sy.t
$KIT_WRAP ./RWC+po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: RWC+po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/RWC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 RWC

{
 0:X0=x; 0:X2=y;
 1:X0=x; 1:X2=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | MOV W1,#1   | MOV W1,#1   ;
 LDR W3,[X2] | STR W1,[X2] | STR W1,[X0] ;
             | LDR W3,[X0] |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat RWC.t
$KIT_WRAP ./RWC.exe -q $LITMUSOPTS || echo "KIT: RWC.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ld+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.ld+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ld+addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1                  ;
 MOV W0,#2   | LDR W0,[X3]         ;
 STR W0,[X1] | EOR W2,W0,W0        ;
 DMB LD      | MOV W4,#1           ;
 MOV W2,#1   | STR W4,[X1,W2,SXTW] ;
 STR W2,[X3] |                     ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ld+addr.t
$KIT_WRAP ./S+dmb.ld+addr.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ld+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ld+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.ld+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ld+ctrl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | CBNZ W0,LC00 ;
 DMB LD      | LC00:        ;
 MOV W2,#1   | MOV W2,#1    ;
 STR W2,[X3] | STR W2,[X1]  ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ld+ctrl.t
$KIT_WRAP ./S+dmb.ld+ctrl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ld+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ld+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.ld+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ld+data

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | EOR W2,W0,W0 ;
 DMB LD      | ADD W2,W2,#1 ;
 MOV W2,#1   | STR W2,[X1]  ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ld+data.t
$KIT_WRAP ./S+dmb.ld+data.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ld+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ld+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | DMB SY      ;
 DMB LD      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ld+dmb.sy.t
$KIT_WRAP ./S+dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ld+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.ld+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ld+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1   ;
 DMB LD      | STR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ld+po.t
$KIT_WRAP ./S+dmb.ld+po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ld+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ld+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.ld+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ld+poal

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDAR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1    ;
 DMB LD      | STLR W2,[X1] ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ld+poal.t
$KIT_WRAP ./S+dmb.ld+poal.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ld+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ld+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.ld+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ld+poap

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDAR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1    ;
 DMB LD      | STR W2,[X1]  ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ld+poap.t
$KIT_WRAP ./S+dmb.ld+poap.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ld+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ld+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.ld+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ld+popl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | MOV W2,#1    ;
 DMB LD      | STLR W2,[X1] ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ld+popl.t
$KIT_WRAP ./S+dmb.ld+popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ld+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.lds

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | DMB LD      ;
 DMB LD      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.lds.t
$KIT_WRAP ./S+dmb.lds.exe -q $LITMUSOPTS || echo "KIT: S+dmb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1                  ;
 MOV W0,#2   | LDR W0,[X3]         ;
 STR W0,[X1] | EOR W2,W0,W0        ;
 DMB ST      | MOV W4,#1           ;
 MOV W2,#1   | STR W4,[X1,W2,SXTW] ;
 STR W2,[X3] |                     ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.st+addr.t
$KIT_WRAP ./S+dmb.st+addr.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.st+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+ctrl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | CBNZ W0,LC00 ;
 DMB ST      | LC00:        ;
 MOV W2,#1   | MOV W2,#1    ;
 STR W2,[X3] | STR W2,[X1]  ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.st+ctrl.t
$KIT_WRAP ./S+dmb.st+ctrl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.st+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+dmb.st+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.st+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | DMB LD      ;
 DMB ST      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.st+dmb.ld.t
$KIT_WRAP ./S+dmb.st+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | DMB SY      ;
 DMB ST      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.st+dmb.sy.t
$KIT_WRAP ./S+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+dmb.st+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.st+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+poal

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDAR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1    ;
 DMB ST      | STLR W2,[X1] ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.st+poal.t
$KIT_WRAP ./S+dmb.st+poal.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.st+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+dmb.st+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.st+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+popl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | MOV W2,#1    ;
 DMB ST      | STLR W2,[X1] ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.st+popl.t
$KIT_WRAP ./S+dmb.st+popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1                  ;
 MOV W0,#2   | LDR W0,[X3]         ;
 STR W0,[X1] | EOR W2,W0,W0        ;
 DMB SY      | MOV W4,#1           ;
 MOV W2,#1   | STR W4,[X1,W2,SXTW] ;
 STR W2,[X3] |                     ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+addr.t
$KIT_WRAP ./S+dmb.sy+addr.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.sy+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ctrl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | CBNZ W0,LC00 ;
 DMB SY      | LC00:        ;
 MOV W2,#1   | MOV W2,#1    ;
 STR W2,[X3] | STR W2,[X1]  ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+ctrl.t
$KIT_WRAP ./S+dmb.sy+ctrl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.sy+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+dmb.sy+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.sy+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | DMB LD      ;
 DMB SY      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dmb.ld.t
$KIT_WRAP ./S+dmb.sy+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+dmb.sy+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.sy+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+poal

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDAR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1    ;
 DMB SY      | STLR W2,[X1] ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+poal.t
$KIT_WRAP ./S+dmb.sy+poal.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.sy+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+dmb.sy+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.sy+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+popl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | MOV W2,#1    ;
 DMB SY      | STLR W2,[X1] ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+popl.t
$KIT_WRAP ./S+dmb.sy+popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sys

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | DMB SY      ;
 DMB SY      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sys.t
$KIT_WRAP ./S+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+po+addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1                  ;
 MOV W0,#2   | LDR W0,[X3]         ;
 STR W0,[X1] | EOR W2,W0,W0        ;
 MOV W2,#1   | MOV W4,#1           ;
 STR W2,[X3] | STR W4,[X1,W2,SXTW] ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+po+addr.t
$KIT_WRAP ./S+po+addr.exe -q $LITMUSOPTS || echo "KIT: S+po+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+po+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+po+ctrl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | CBNZ W0,LC00 ;
 MOV W2,#1   | LC00:        ;
 STR W2,[X3] | MOV W2,#1    ;
             | STR W2,[X1]  ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+po+ctrl.t
$KIT_WRAP ./S+po+ctrl.exe -q $LITMUSOPTS || echo "KIT: S+po+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+po+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+po+data

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | EOR W2,W0,W0 ;
 MOV W2,#1   | ADD W2,W2,#1 ;
 STR W2,[X3] | STR W2,[X1]  ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+po+data.t
$KIT_WRAP ./S+po+data.exe -q $LITMUSOPTS || echo "KIT: S+po+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+po+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+po+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | DMB LD      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+po+dmb.ld.t
$KIT_WRAP ./S+po+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+po+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+po+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | DMB SY      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+po+dmb.sy.t
$KIT_WRAP ./S+po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+po+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+po+poal

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDAR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1    ;
 MOV W2,#1   | STLR W2,[X1] ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+po+poal.t
$KIT_WRAP ./S+po+poal.exe -q $LITMUSOPTS || echo "KIT: S+po+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+po+poap

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDAR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1    ;
 MOV W2,#1   | STR W2,[X1]  ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+po+poap.t
$KIT_WRAP ./S+po+poap.exe -q $LITMUSOPTS || echo "KIT: S+po+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+po+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+po+popl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | MOV W2,#1    ;
 MOV W2,#1   | STLR W2,[X1] ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+po+popl.t
$KIT_WRAP ./S+po+popl.exe -q $LITMUSOPTS || echo "KIT: S+po+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+popl+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+popl+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+popl+addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1                  ;
 MOV W0,#2    | LDR W0,[X3]         ;
 STR W0,[X1]  | EOR W2,W0,W0        ;
 MOV W2,#1    | MOV W4,#1           ;
 STLR W2,[X3] | STR W4,[X1,W2,SXTW] ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+popl+addr.t
$KIT_WRAP ./S+popl+addr.exe -q $LITMUSOPTS || echo "KIT: S+popl+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+popl+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+popl+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+popl+ctrl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#2    | LDR W0,[X3]  ;
 STR W0,[X1]  | CBNZ W0,LC00 ;
 MOV W2,#1    | LC00:        ;
 STLR W2,[X3] | MOV W2,#1    ;
              | STR W2,[X1]  ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+popl+ctrl.t
$KIT_WRAP ./S+popl+ctrl.exe -q $LITMUSOPTS || echo "KIT: S+popl+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+popl+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+popl+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+popl+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+popl+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+popl+dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 MOV W0,#2    | LDR W0,[X3] ;
 STR W0,[X1]  | DMB LD      ;
 MOV W2,#1    | MOV W2,#1   ;
 STLR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+popl+dmb.ld.t
$KIT_WRAP ./S+popl+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+popl+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+popl+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 MOV W0,#2    | LDR W0,[X3] ;
 STR W0,[X1]  | DMB SY      ;
 MOV W2,#1    | MOV W2,#1   ;
 STLR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+popl+dmb.sy.t
$KIT_WRAP ./S+popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+popl+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+popl+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+popl+poal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+popl+poal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+popl+poal

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#2    | LDAR W0,[X3] ;
 STR W0,[X1]  | MOV W2,#1    ;
 MOV W2,#1    | STLR W2,[X1] ;
 STLR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+popl+poal.t
$KIT_WRAP ./S+popl+poal.exe -q $LITMUSOPTS || echo "KIT: S+popl+poal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+popl+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+popl+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+popls.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S+popls.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+popls

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#2    | LDR W0,[X3]  ;
 STR W0,[X1]  | MOV W2,#1    ;
 MOV W2,#1    | STLR W2,[X1] ;
 STLR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+popls.t
$KIT_WRAP ./S+popls.exe -q $LITMUSOPTS || echo "KIT: S+popls.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/S.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S.t
$KIT_WRAP ./S.exe -q $LITMUSOPTS || echo "KIT: S.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ld+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.ld+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ld+dmb.st

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DMB LD      | DMB ST      ;
 LDR W3,[X2] | LDR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ld+dmb.st.t
$KIT_WRAP ./SB+dmb.ld+dmb.st.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ld+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ld+dmb.sy

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DMB LD      | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ld+dmb.sy.t
$KIT_WRAP ./SB+dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ld+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.ld+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ld+po

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DMB LD      | LDR W3,[X1] ;
 LDR W3,[X2] |             ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ld+po.t
$KIT_WRAP ./SB+dmb.ld+po.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ld+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ld+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.ld+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ld+pola

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#1    ;
 STR W0,[X1] | STLR W0,[X2] ;
 DMB LD      | LDAR W3,[X1] ;
 LDR W3,[X2] |              ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ld+pola.t
$KIT_WRAP ./SB+dmb.ld+pola.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ld+pola.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ld+polp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.ld+polp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ld+polp

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#1    ;
 STR W0,[X1] | STLR W0,[X2] ;
 DMB LD      | LDR W3,[X1]  ;
 LDR W3,[X2] |              ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ld+polp.t
$KIT_WRAP ./SB+dmb.ld+polp.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ld+polp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ld+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.ld+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ld+polq

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STLR W0,[X2]  ;
 DMB LD      | LDAPR W3,[X1] ;
 LDR W3,[X2] |               ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ld+polq.t
$KIT_WRAP ./SB+dmb.ld+polq.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ld+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ld+popa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.ld+popa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ld+popa

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#1    ;
 STR W0,[X1] | STR W0,[X2]  ;
 DMB LD      | LDAR W3,[X1] ;
 LDR W3,[X2] |              ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ld+popa.t
$KIT_WRAP ./SB+dmb.ld+popa.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ld+popa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.lds

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DMB LD      | DMB LD      ;
 LDR W3,[X2] | LDR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.lds.t
$KIT_WRAP ./SB+dmb.lds.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.st+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+dmb.st+polp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.st+polp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.st+polp

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#1    ;
 STR W0,[X1] | STLR W0,[X2] ;
 DMB ST      | LDR W3,[X1]  ;
 LDR W3,[X2] |              ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.st+polp.t
$KIT_WRAP ./SB+dmb.st+polp.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.st+polp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.st+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.st+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+dmb.st+popa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.st+popa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.st+popa

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#1    ;
 STR W0,[X1] | STR W0,[X2]  ;
 DMB ST      | LDAR W3,[X1] ;
 LDR W3,[X2] |              ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.st+popa.t
$KIT_WRAP ./SB+dmb.st+popa.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.st+popa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.sy+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+dmb.sy+polp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.sy+polp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sy+polp

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#1    ;
 STR W0,[X1] | STLR W0,[X2] ;
 DMB SY      | LDR W3,[X1]  ;
 LDR W3,[X2] |              ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.sy+polp.t
$KIT_WRAP ./SB+dmb.sy+polp.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sy+polp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sy+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.sy+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+dmb.sy+popa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.sy+popa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sy+popa

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#1    ;
 STR W0,[X1] | STR W0,[X2]  ;
 DMB SY      | LDAR W3,[X1] ;
 LDR W3,[X2] |              ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.sy+popa.t
$KIT_WRAP ./SB+dmb.sy+popa.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sy+popa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+po+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+po+polp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+po+polp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+po+polp

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#1    ;
 STR W0,[X1] | STLR W0,[X2] ;
 LDR W3,[X2] | LDR W3,[X1]  ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+po+polp.t
$KIT_WRAP ./SB+po+polp.exe -q $LITMUSOPTS || echo "KIT: SB+po+polp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+po+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+po+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+po+popa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+po+popa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+po+popa

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#1    ;
 STR W0,[X1] | STR W0,[X2]  ;
 LDR W3,[X2] | LDAR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+po+popa.t
$KIT_WRAP ./SB+po+popa.exe -q $LITMUSOPTS || echo "KIT: SB+po+popa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+pola+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+pola+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+polas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+polp+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+polp+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+polp+pola

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0           | P1           ;
 MOV W0,#1    | MOV W0,#1    ;
 STLR W0,[X1] | STLR W0,[X2] ;
 LDR W3,[X2]  | LDAR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+polp+pola.t
$KIT_WRAP ./SB+polp+pola.exe -q $LITMUSOPTS || echo "KIT: SB+polp+pola.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+polp+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+polp+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+polp+polq

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0           | P1            ;
 MOV W0,#1    | MOV W0,#1     ;
 STLR W0,[X1] | STLR W0,[X2]  ;
 LDR W3,[X2]  | LDAPR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+polp+polq.t
$KIT_WRAP ./SB+polp+polq.exe -q $LITMUSOPTS || echo "KIT: SB+polp+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+polps.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+polps.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+polps

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0           | P1           ;
 MOV W0,#1    | MOV W0,#1    ;
 STLR W0,[X1] | STLR W0,[X2] ;
 LDR W3,[X2]  | LDR W3,[X1]  ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+polps.t
$KIT_WRAP ./SB+polps.exe -q $LITMUSOPTS || echo "KIT: SB+polps.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+polqs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+polqs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+popa+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+popa+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+popa+pola

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0           | P1           ;
 MOV W0,#1    | MOV W0,#1    ;
 STR W0,[X1]  | STLR W0,[X2] ;
 LDAR W3,[X2] | LDAR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+popa+pola.t
$KIT_WRAP ./SB+popa+pola.exe -q $LITMUSOPTS || echo "KIT: SB+popa+pola.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+popa+polp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+popa+polp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+popa+polp

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0           | P1           ;
 MOV W0,#1    | MOV W0,#1    ;
 STR W0,[X1]  | STLR W0,[X2] ;
 LDAR W3,[X2] | LDR W3,[X1]  ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+popa+polp.t
$KIT_WRAP ./SB+popa+polp.exe -q $LITMUSOPTS || echo "KIT: SB+popa+polp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+popa+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+popa+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+popa+polq

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0           | P1            ;
 MOV W0,#1    | MOV W0,#1     ;
 STR W0,[X1]  | STLR W0,[X2]  ;
 LDAR W3,[X2] | LDAPR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+popa+polq.t
$KIT_WRAP ./SB+popa+polq.exe -q $LITMUSOPTS || echo "KIT: SB+popa+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+popas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+popas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+popas

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0           | P1           ;
 MOV W0,#1    | MOV W0,#1    ;
 STR W0,[X1]  | STR W0,[X2]  ;
 LDAR W3,[X2] | LDAR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+popas.t
$KIT_WRAP ./SB+popas.exe -q $LITMUSOPTS || echo "KIT: SB+popas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi+rfi-addr+rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+rfi+rfi-addr+rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+rfi+rfi-addr+rfi-po

{
 0:X1=x; 0:X5=y;
 1:X1=x; 1:X5=y;
}
 P0                  | P1          ;
 MOV W0,#1           | MOV W0,#1   ;
 STR W0,[X1]         | STR W0,[X5] ;
 LDR W2,[X1]         | LDR W2,[X5] ;
 EOR W3,W2,W2        | LDR W3,[X1] ;
 LDR W4,[X5,W3,SXTW] |             ;

exists (0:X2=1 /\ 0:X4=0 /\ 1:X2=1 /\ 1:X3=0)
Generated assembler
EOF
cat SB+rfi+rfi-addr+rfi-po.t
$KIT_WRAP ./SB+rfi+rfi-addr+rfi-po.exe -q $LITMUSOPTS || echo "KIT: SB+rfi+rfi-addr+rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi+rfi-addrs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+rfi+rfi-addrs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+rfi+rfi-addrs

{
 0:X1=x; 0:X5=y;
 1:X1=x; 1:X5=y;
}
 P0                  | P1                  ;
 MOV W0,#1           | MOV W0,#1           ;
 STR W0,[X1]         | STR W0,[X5]         ;
 LDR W2,[X1]         | LDR W2,[X5]         ;
 EOR W3,W2,W2        | EOR W3,W2,W2        ;
 LDR W4,[X5,W3,SXTW] | LDR W4,[X1,W3,SXTW] ;

exists (0:X2=1 /\ 0:X4=0 /\ 1:X2=1 /\ 1:X4=0)
Generated assembler
EOF
cat SB+rfi+rfi-addrs.t
$KIT_WRAP ./SB+rfi+rfi-addrs.exe -q $LITMUSOPTS || echo "KIT: SB+rfi+rfi-addrs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi+rfi-dmb.sy+rfi-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+rfi+rfi-dmb.sy+rfi-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+rfi+rfi-dmb.sy+rfi-addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1                  ;
 MOV W0,#1   | MOV W0,#1           ;
 STR W0,[X1] | STR W0,[X3]         ;
 LDR W2,[X1] | LDR W2,[X3]         ;
 DMB SY      | EOR W4,W2,W2        ;
 LDR W4,[X3] | LDR W5,[X1,W4,SXTW] ;

exists (0:X2=1 /\ 0:X4=0 /\ 1:X2=1 /\ 1:X5=0)
Generated assembler
EOF
cat SB+rfi+rfi-dmb.sy+rfi-addr.t
$KIT_WRAP ./SB+rfi+rfi-dmb.sy+rfi-addr.exe -q $LITMUSOPTS || echo "KIT: SB+rfi+rfi-dmb.sy+rfi-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi+rfi-dmb.sy+rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+rfi+rfi-dmb.sy+rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+rfi+rfi-dmb.sy+rfi-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X3] ;
 LDR W2,[X1] | LDR W2,[X3] ;
 DMB SY      | LDR W4,[X1] ;
 LDR W4,[X3] |             ;

exists (0:X2=1 /\ 0:X4=0 /\ 1:X2=1 /\ 1:X4=0)
Generated assembler
EOF
cat SB+rfi+rfi-dmb.sy+rfi-po.t
$KIT_WRAP ./SB+rfi+rfi-dmb.sy+rfi-po.exe -q $LITMUSOPTS || echo "KIT: SB+rfi+rfi-dmb.sy+rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi+rfi-dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+rfi+rfi-dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+rfi+rfi-dmb.sys

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X3] ;
 LDR W2,[X1] | LDR W2,[X3] ;
 DMB SY      | DMB SY      ;
 LDR W4,[X3] | LDR W4,[X1] ;

exists (0:X2=1 /\ 0:X4=0 /\ 1:X2=1 /\ 1:X4=0)
Generated assembler
EOF
cat SB+rfi+rfi-dmb.sys.t
$KIT_WRAP ./SB+rfi+rfi-dmb.sys.exe -q $LITMUSOPTS || echo "KIT: SB+rfi+rfi-dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi+rfi-pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB+rfi+rfi-pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+rfi+rfi-pos

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X3] ;
 LDR W2,[X1] | LDR W2,[X3] ;
 LDR W4,[X3] | LDR W4,[X1] ;

exists (0:X2=1 /\ 0:X4=0 /\ 1:X2=1 /\ 1:X4=0)
Generated assembler
EOF
cat SB+rfi+rfi-pos.t
$KIT_WRAP ./SB+rfi+rfi-pos.exe -q $LITMUSOPTS || echo "KIT: SB+rfi+rfi-pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/SB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f WRC+addr+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+addr+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+addr+dmb.sy

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
 2:X0=x;
}
 P0                  | P1          | P2          ;
 LDR W1,[X0]         | LDR W1,[X4] | MOV W1,#1   ;
 EOR W2,W1,W1        | DMB SY      | STR W1,[X0] ;
 MOV W3,#1           | LDR W2,[X0] |             ;
 STR W3,[X4,W2,SXTW] |             |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+addr+dmb.sy.t
$KIT_WRAP ./WRC+addr+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+addr+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+addr+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+addr+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+addr+po

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
 2:X0=x;
}
 P0                  | P1          | P2          ;
 LDR W1,[X0]         | LDR W1,[X4] | MOV W1,#1   ;
 EOR W2,W1,W1        | LDR W2,[X0] | STR W1,[X0] ;
 MOV W3,#1           |             |             ;
 STR W3,[X4,W2,SXTW] |             |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+addr+po.t
$KIT_WRAP ./WRC+addr+po.exe -q $LITMUSOPTS || echo "KIT: WRC+addr+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+addr+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+addr+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+addr+poap

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
 2:X0=x;
}
 P0                  | P1           | P2          ;
 LDR W1,[X0]         | LDAR W1,[X4] | MOV W1,#1   ;
 EOR W2,W1,W1        | LDR W2,[X0]  | STR W1,[X0] ;
 MOV W3,#1           |              |             ;
 STR W3,[X4,W2,SXTW] |              |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+addr+poap.t
$KIT_WRAP ./WRC+addr+poap.exe -q $LITMUSOPTS || echo "KIT: WRC+addr+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+addrs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+addrs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+addrs

{
 0:X0=x; 0:X4=y;
 1:X0=x; 1:X4=y;
 2:X0=x;
}
 P0                  | P1                  | P2          ;
 LDR W1,[X0]         | LDR W1,[X4]         | MOV W1,#1   ;
 EOR W2,W1,W1        | EOR W2,W1,W1        | STR W1,[X0] ;
 MOV W3,#1           | LDR W3,[X0,W2,SXTW] |             ;
 STR W3,[X4,W2,SXTW] |                     |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat WRC+addrs.t
$KIT_WRAP ./WRC+addrs.exe -q $LITMUSOPTS || echo "KIT: WRC+addrs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+data+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+data+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f WRC+data+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+data+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+data+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1          | P2          ;
 LDR W1,[X0]  | LDR W1,[X3] | MOV W1,#1   ;
 EOR W2,W1,W1 | DMB SY      | STR W1,[X0] ;
 ADD W2,W2,#1 | LDR W2,[X0] |             ;
 STR W2,[X3]  |             |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+data+dmb.sy.t
$KIT_WRAP ./WRC+data+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+data+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+data+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+data+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+data+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1          | P2          ;
 LDR W1,[X0]  | LDR W1,[X3] | MOV W1,#1   ;
 EOR W2,W1,W1 | LDR W2,[X0] | STR W1,[X0] ;
 ADD W2,W2,#1 |             |             ;
 STR W2,[X3]  |             |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+data+po.t
$KIT_WRAP ./WRC+data+po.exe -q $LITMUSOPTS || echo "KIT: WRC+data+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+data+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+data+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f WRC+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dmb.sy+addr

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1                  | P2          ;
 LDR W1,[X0] | LDR W1,[X3]         | MOV W1,#1   ;
 DMB SY      | EOR W2,W1,W1        | STR W1,[X0] ;
 MOV W2,#1   | LDR W4,[X0,W2,SXTW] |             ;
 STR W2,[X3] |                     |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X4=0)
Generated assembler
EOF
cat WRC+dmb.sy+addr.t
$KIT_WRAP ./WRC+dmb.sy+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+dmb.sy+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dmb.sy+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | LDR W1,[X3] | MOV W1,#1   ;
 DMB SY      | LDR W2,[X0] | STR W1,[X0] ;
 MOV W2,#1   |             |             ;
 STR W2,[X3] |             |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+dmb.sy+po.t
$KIT_WRAP ./WRC+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: WRC+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+dmb.sy+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+dmb.sy+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dmb.sy+poap

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1           | P2          ;
 LDR W1,[X0] | LDAR W1,[X3] | MOV W1,#1   ;
 DMB SY      | LDR W2,[X0]  | STR W1,[X0] ;
 MOV W2,#1   |              |             ;
 STR W2,[X3] |              |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+dmb.sy+poap.t
$KIT_WRAP ./WRC+dmb.sy+poap.exe -q $LITMUSOPTS || echo "KIT: WRC+dmb.sy+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dmb.sys

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | LDR W1,[X3] | MOV W1,#1   ;
 DMB SY      | DMB SY      | STR W1,[X0] ;
 MOV W2,#1   | LDR W2,[X0] |             ;
 STR W2,[X3] |             |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+dmb.sys.t
$KIT_WRAP ./WRC+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: WRC+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+po+addr

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1                  | P2          ;
 LDR W1,[X0] | LDR W1,[X3]         | MOV W1,#1   ;
 MOV W2,#1   | EOR W2,W1,W1        | STR W1,[X0] ;
 STR W2,[X3] | LDR W4,[X0,W2,SXTW] |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X4=0)
Generated assembler
EOF
cat WRC+po+addr.t
$KIT_WRAP ./WRC+po+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+po+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+po+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | LDR W1,[X3] | MOV W1,#1   ;
 MOV W2,#1   | DMB SY      | STR W1,[X0] ;
 STR W2,[X3] | LDR W2,[X0] |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+po+dmb.sy.t
$KIT_WRAP ./WRC+po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+po+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+po+poap

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1           | P2          ;
 LDR W1,[X0] | LDAR W1,[X3] | MOV W1,#1   ;
 MOV W2,#1   | LDR W2,[X0]  | STR W1,[X0] ;
 STR W2,[X3] |              |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+po+poap.t
$KIT_WRAP ./WRC+po+poap.exe -q $LITMUSOPTS || echo "KIT: WRC+po+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+poap+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+poap+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+poap+addr

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1                  | P2          ;
 LDAR W1,[X0] | LDR W1,[X3]         | MOV W1,#1   ;
 MOV W2,#1    | EOR W2,W1,W1        | STR W1,[X0] ;
 STR W2,[X3]  | LDR W4,[X0,W2,SXTW] |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X4=0)
Generated assembler
EOF
cat WRC+poap+addr.t
$KIT_WRAP ./WRC+poap+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+poap+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+poap+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+poap+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+poap+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1          | P2          ;
 LDAR W1,[X0] | LDR W1,[X3] | MOV W1,#1   ;
 MOV W2,#1    | DMB SY      | STR W1,[X0] ;
 STR W2,[X3]  | LDR W2,[X0] |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+poap+dmb.sy.t
$KIT_WRAP ./WRC+poap+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+poap+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+poap+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+poap+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+poap+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1          | P2          ;
 LDAR W1,[X0] | LDR W1,[X3] | MOV W1,#1   ;
 MOV W2,#1    | LDR W2,[X0] | STR W1,[X0] ;
 STR W2,[X3]  |             |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+poap+po.t
$KIT_WRAP ./WRC+poap+po.exe -q $LITMUSOPTS || echo "KIT: WRC+poap+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+poaps.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC+poaps.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+poaps

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1           | P2          ;
 LDAR W1,[X0] | LDAR W1,[X3] | MOV W1,#1   ;
 MOV W2,#1    | LDR W2,[X0]  | STR W1,[X0] ;
 STR W2,[X3]  |              |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+poaps.t
$KIT_WRAP ./WRC+poaps.exe -q $LITMUSOPTS || echo "KIT: WRC+poaps.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WRC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | LDR W1,[X3] | MOV W1,#1   ;
 MOV W2,#1   | LDR W2,[X0] | STR W1,[X0] ;
 STR W2,[X3] |             |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC.t
$KIT_WRAP ./WRC.exe -q $LITMUSOPTS || echo "KIT: WRC.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WWC+data+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WWC+data+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WWC+data+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1          | P2          ;
 LDR W1,[X0]  | MOV W1,#2   | MOV W1,#1   ;
 EOR W2,W1,W1 | STR W1,[X3] | STR W1,[X0] ;
 ADD W2,W2,#1 | DMB SY      |             ;
 STR W2,[X3]  | LDR W2,[X0] |             ;

exists ([y]=2 /\ 0:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WWC+data+dmb.sy.t
$KIT_WRAP ./WWC+data+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WWC+data+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WWC+data+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WWC+data+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WWC+data+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1          | P2          ;
 LDR W1,[X0]  | MOV W1,#2   | MOV W1,#1   ;
 EOR W2,W1,W1 | STR W1,[X3] | STR W1,[X0] ;
 ADD W2,W2,#1 | LDR W2,[X0] |             ;
 STR W2,[X3]  |             |             ;

exists ([y]=2 /\ 0:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WWC+data+po.t
$KIT_WRAP ./WWC+data+po.exe -q $LITMUSOPTS || echo "KIT: WWC+data+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WWC+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WWC+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WWC+dmb.sy+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | MOV W1,#2   | MOV W1,#1   ;
 DMB SY      | STR W1,[X3] | STR W1,[X0] ;
 MOV W2,#1   | LDR W2,[X0] |             ;
 STR W2,[X3] |             |             ;

exists ([y]=2 /\ 0:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WWC+dmb.sy+po.t
$KIT_WRAP ./WWC+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: WWC+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WWC+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WWC+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WWC+dmb.sys

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | MOV W1,#2   | MOV W1,#1   ;
 DMB SY      | STR W1,[X3] | STR W1,[X0] ;
 MOV W2,#1   | DMB SY      |             ;
 STR W2,[X3] | LDR W2,[X0] |             ;

exists ([y]=2 /\ 0:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WWC+dmb.sys.t
$KIT_WRAP ./WWC+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: WWC+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WWC+po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WWC+po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WWC+po+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | MOV W1,#2   | MOV W1,#1   ;
 MOV W2,#1   | STR W1,[X3] | STR W1,[X0] ;
 STR W2,[X3] | DMB SY      |             ;
             | LDR W2,[X0] |             ;

exists ([y]=2 /\ 0:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WWC+po+dmb.sy.t
$KIT_WRAP ./WWC+po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WWC+po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WWC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/aarch64/WWC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WWC

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0          | P1          | P2          ;
 LDR W1,[X0] | MOV W1,#2   | MOV W1,#1   ;
 MOV W2,#1   | STR W1,[X3] | STR W1,[X0] ;
 STR W2,[X3] | LDR W2,[X0] |             ;

exists ([y]=2 /\ 0:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WWC.t
$KIT_WRAP ./WWC.exe -q $LITMUSOPTS || echo "KIT: WWC.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/generated_aarch64 generated/aarch64/2+2W+dmb.ld+dmb.st.litmus generated/aarch64/2+2W+dmb.ld+dmb.sy.litmus generated/aarch64/2+2W+dmb.ld+po.litmus generated/aarch64/2+2W+dmb.ld+popl.litmus generated/aarch64/2+2W+dmb.lds.litmus generated/aarch64/2+2W+dmb.st+dmb.sy.litmus generated/aarch64/2+2W+dmb.st+po.litmus generated/aarch64/2+2W+dmb.st+popl.litmus generated/aarch64/2+2W+dmb.sts.litmus generated/aarch64/2+2W+dmb.sy+po.litmus generated/aarch64/2+2W+dmb.sy+popl.litmus generated/aarch64/2+2W+dmb.sys.litmus generated/aarch64/2+2W+po+popl.litmus generated/aarch64/2+2W+popls.litmus generated/aarch64/2+2W.litmus generated/aarch64/IRIW+addr+po.litmus generated/aarch64/IRIW+addr+poap.litmus generated/aarch64/IRIW+addrs.litmus generated/aarch64/IRIW+dmb.sy+addr.litmus generated/aarch64/IRIW+dmb.sy+po.litmus generated/aarch64/IRIW+dmb.sy+poap.litmus generated/aarch64/IRIW+dmb.sys.litmus generated/aarch64/IRIW+po+poap.litmus generated/aarch64/IRIW+poaps.litmus generated/aarch64/IRIW.litmus generated/aarch64/ISA2+dmb.sy+data+addr.litmus generated/aarch64/ISA2+dmb.sy+data+po.litmus generated/aarch64/ISA2+dmb.sy+data+poap.litmus generated/aarch64/ISA2+dmb.sy+po+addr.litmus generated/aarch64/ISA2+dmb.sy+po+po.litmus generated/aarch64/ISA2+dmb.sy+po+poap.litmus generated/aarch64/ISA2+dmb.sy+poap+addr.litmus generated/aarch64/ISA2+dmb.sy+poap+po.litmus generated/aarch64/ISA2+dmb.sy+poap+poap.litmus generated/aarch64/ISA2+po+data+addr.litmus generated/aarch64/ISA2+po+data+po.litmus generated/aarch64/ISA2+po+data+poap.litmus generated/aarch64/ISA2+po+po+addr.litmus generated/aarch64/ISA2+po+po+poap.litmus generated/aarch64/ISA2+po+poap+addr.litmus generated/aarch64/ISA2+po+poap+po.litmus generated/aarch64/ISA2+po+poap+poap.litmus generated/aarch64/ISA2+popl+data+addr.litmus generated/aarch64/ISA2+popl+data+po.litmus generated/aarch64/ISA2+popl+data+poap.litmus generated/aarch64/ISA2+popl+po+addr.litmus generated/aarch64/ISA2+popl+po+po.litmus generated/aarch64/ISA2+popl+po+poap.litmus generated/aarch64/ISA2+popl+poap+addr.litmus generated/aarch64/ISA2+popl+poap+po.litmus generated/aarch64/ISA2+popl+poap+poap.litmus generated/aarch64/ISA2.litmus generated/aarch64/LB+addr+ctrl.litmus generated/aarch64/LB+addr+data.litmus generated/aarch64/LB+addr+po.litmus generated/aarch64/LB+addr+poal.litmus generated/aarch64/LB+addr+poap.litmus generated/aarch64/LB+addr+popl.litmus generated/aarch64/LB+addrs.litmus generated/aarch64/LB+ctrl+po.litmus generated/aarch64/LB+ctrl+poal.litmus generated/aarch64/LB+ctrl+poap.litmus generated/aarch64/LB+ctrl+popl.litmus generated/aarch64/LB+ctrls.litmus generated/aarch64/LB+data+ctrl.litmus generated/aarch64/LB+data+po.litmus generated/aarch64/LB+data+poal.litmus generated/aarch64/LB+data+poap.litmus generated/aarch64/LB+data+popl.litmus generated/aarch64/LB+datas.litmus generated/aarch64/LB+dmb.ld+addr.litmus generated/aarch64/LB+dmb.ld+ctrl.litmus generated/aarch64/LB+dmb.ld+data.litmus generated/aarch64/LB+dmb.ld+dmb.sy.litmus generated/aarch64/LB+dmb.ld+po.litmus generated/aarch64/LB+dmb.ld+poal.litmus generated/aarch64/LB+dmb.ld+poap.litmus generated/aarch64/LB+dmb.ld+popl.litmus generated/aarch64/LB+dmb.lds.litmus generated/aarch64/LB+dmb.sy+addr.litmus generated/aarch64/LB+dmb.sy+ctrl.litmus generated/aarch64/LB+dmb.sy+data.litmus generated/aarch64/LB+dmb.sy+po.litmus generated/aarch64/LB+dmb.sy+poal.litmus generated/aarch64/LB+dmb.sy+poap.litmus generated/aarch64/LB+dmb.sy+popl.litmus generated/aarch64/LB+dmb.sys.litmus generated/aarch64/LB+po+poal.litmus generated/aarch64/LB+po+poap.litmus generated/aarch64/LB+po+popl.litmus generated/aarch64/LB+poals.litmus generated/aarch64/LB+poap+poal.litmus generated/aarch64/LB+poaps.litmus generated/aarch64/LB+popl+poal.litmus generated/aarch64/LB+popl+poap.litmus generated/aarch64/LB+popls.litmus generated/aarch64/LB+rel+ctrl+ctrl+popl.litmus generated/aarch64/LB+rel+ctrl+ctrls.litmus generated/aarch64/LB+rel+ctrl+popls.litmus generated/aarch64/LB.litmus generated/aarch64/MP+dmb.ld+addr.litmus generated/aarch64/MP+dmb.ld+ctrl.litmus generated/aarch64/MP+dmb.ld+ctrlisb.litmus generated/aarch64/MP+dmb.ld+dmb.st.litmus generated/aarch64/MP+dmb.ld+dmb.sy.litmus generated/aarch64/MP+dmb.ld+po.litmus generated/aarch64/MP+dmb.ld+poap.litmus generated/aarch64/MP+dmb.ld+poqp.litmus generated/aarch64/MP+dmb.lds.litmus generated/aarch64/MP+dmb.st+addr.litmus generated/aarch64/MP+dmb.st+ctrl.litmus generated/aarch64/MP+dmb.st+ctrlisb.litmus generated/aarch64/MP+dmb.st+dmb.ld.litmus generated/aarch64/MP+dmb.st+dmb.sy.litmus generated/aarch64/MP+dmb.st+po.litmus generated/aarch64/MP+dmb.st+poap.litmus generated/aarch64/MP+dmb.st+poqp.litmus generated/aarch64/MP+dmb.sts.litmus generated/aarch64/MP+dmb.sy+addr.litmus generated/aarch64/MP+dmb.sy+ctrl.litmus generated/aarch64/MP+dmb.sy+ctrlisb.litmus generated/aarch64/MP+dmb.sy+dmb.ld.litmus generated/aarch64/MP+dmb.sy+dmb.st.litmus generated/aarch64/MP+dmb.sy+po.litmus generated/aarch64/MP+dmb.sy+poap.litmus generated/aarch64/MP+dmb.sy+poqp.litmus generated/aarch64/MP+dmb.sys.litmus generated/aarch64/MP+po+addr.litmus generated/aarch64/MP+po+ctrl.litmus generated/aarch64/MP+po+ctrlisb.litmus generated/aarch64/MP+po+dmb.ld.litmus generated/aarch64/MP+po+dmb.st.litmus generated/aarch64/MP+po+dmb.sy.litmus generated/aarch64/MP+po+poap.litmus generated/aarch64/MP+po+poqp.litmus generated/aarch64/MP+popl+addr.litmus generated/aarch64/MP+popl+ctrl.litmus generated/aarch64/MP+popl+ctrlisb.litmus generated/aarch64/MP+popl+dmb.ld.litmus generated/aarch64/MP+popl+dmb.st.litmus generated/aarch64/MP+popl+dmb.sy.litmus generated/aarch64/MP+popl+po.litmus generated/aarch64/MP+popl+poap.litmus generated/aarch64/MP+popl+poqp.litmus generated/aarch64/MP.litmus generated/aarch64/R+dmb.ld+dmb.st.litmus generated/aarch64/R+dmb.ld+dmb.sy.litmus generated/aarch64/R+dmb.ld+po.litmus generated/aarch64/R+dmb.ld+pola.litmus generated/aarch64/R+dmb.ld+polp.litmus generated/aarch64/R+dmb.ld+polq.litmus generated/aarch64/R+dmb.ld+popa.litmus generated/aarch64/R+dmb.lds.litmus generated/aarch64/R+dmb.st+dmb.ld.litmus generated/aarch64/R+dmb.st+dmb.sy.litmus generated/aarch64/R+dmb.st+po.litmus generated/aarch64/R+dmb.st+pola.litmus generated/aarch64/R+dmb.st+polp.litmus generated/aarch64/R+dmb.st+polq.litmus generated/aarch64/R+dmb.st+popa.litmus generated/aarch64/R+dmb.sts.litmus generated/aarch64/R+dmb.sy+dmb.ld.litmus generated/aarch64/R+dmb.sy+dmb.st.litmus generated/aarch64/R+dmb.sy+po.litmus generated/aarch64/R+dmb.sy+pola.litmus generated/aarch64/R+dmb.sy+polp.litmus generated/aarch64/R+dmb.sy+polq.litmus generated/aarch64/R+dmb.sy+popa.litmus generated/aarch64/R+dmb.sys.litmus generated/aarch64/R+po+dmb.ld.litmus generated/aarch64/R+po+dmb.st.litmus generated/aarch64/R+po+dmb.sy.litmus generated/aarch64/R+po+pola.litmus generated/aarch64/R+po+polp.litmus generated/aarch64/R+po+polq.litmus generated/aarch64/R+po+popa.litmus generated/aarch64/R+popl+dmb.ld.litmus generated/aarch64/R+popl+dmb.st.litmus generated/aarch64/R+popl+dmb.sy.litmus generated/aarch64/R+popl+po.litmus generated/aarch64/R+popl+pola.litmus generated/aarch64/R+popl+polp.litmus generated/aarch64/R+popl+polq.litmus generated/aarch64/R+popl+popa.litmus generated/aarch64/R.litmus generated/aarch64/RWC+addr+dmb.sy.litmus generated/aarch64/RWC+addr+po.litmus generated/aarch64/RWC+dmb.sy+po.litmus generated/aarch64/RWC+dmb.sys.litmus generated/aarch64/RWC+po+dmb.sy.litmus generated/aarch64/RWC.litmus generated/aarch64/S+dmb.ld+addr.litmus generated/aarch64/S+dmb.ld+ctrl.litmus generated/aarch64/S+dmb.ld+data.litmus generated/aarch64/S+dmb.ld+dmb.sy.litmus generated/aarch64/S+dmb.ld+po.litmus generated/aarch64/S+dmb.ld+poal.litmus generated/aarch64/S+dmb.ld+poap.litmus generated/aarch64/S+dmb.ld+popl.litmus generated/aarch64/S+dmb.lds.litmus generated/aarch64/S+dmb.st+addr.litmus generated/aarch64/S+dmb.st+ctrl.litmus generated/aarch64/S+dmb.st+data.litmus generated/aarch64/S+dmb.st+dmb.ld.litmus generated/aarch64/S+dmb.st+dmb.sy.litmus generated/aarch64/S+dmb.st+po.litmus generated/aarch64/S+dmb.st+poal.litmus generated/aarch64/S+dmb.st+poap.litmus generated/aarch64/S+dmb.st+popl.litmus generated/aarch64/S+dmb.sy+addr.litmus generated/aarch64/S+dmb.sy+ctrl.litmus generated/aarch64/S+dmb.sy+data.litmus generated/aarch64/S+dmb.sy+dmb.ld.litmus generated/aarch64/S+dmb.sy+po.litmus generated/aarch64/S+dmb.sy+poal.litmus generated/aarch64/S+dmb.sy+poap.litmus generated/aarch64/S+dmb.sy+popl.litmus generated/aarch64/S+dmb.sys.litmus generated/aarch64/S+po+addr.litmus generated/aarch64/S+po+ctrl.litmus generated/aarch64/S+po+data.litmus generated/aarch64/S+po+dmb.ld.litmus generated/aarch64/S+po+dmb.sy.litmus generated/aarch64/S+po+poal.litmus generated/aarch64/S+po+poap.litmus generated/aarch64/S+po+popl.litmus generated/aarch64/S+popl+addr.litmus generated/aarch64/S+popl+ctrl.litmus generated/aarch64/S+popl+data.litmus generated/aarch64/S+popl+dmb.ld.litmus generated/aarch64/S+popl+dmb.sy.litmus generated/aarch64/S+popl+po.litmus generated/aarch64/S+popl+poal.litmus generated/aarch64/S+popl+poap.litmus generated/aarch64/S+popls.litmus generated/aarch64/S.litmus generated/aarch64/SB+dmb.ld+dmb.st.litmus generated/aarch64/SB+dmb.ld+dmb.sy.litmus generated/aarch64/SB+dmb.ld+po.litmus generated/aarch64/SB+dmb.ld+pola.litmus generated/aarch64/SB+dmb.ld+polp.litmus generated/aarch64/SB+dmb.ld+polq.litmus generated/aarch64/SB+dmb.ld+popa.litmus generated/aarch64/SB+dmb.lds.litmus generated/aarch64/SB+dmb.st+dmb.sy.litmus generated/aarch64/SB+dmb.st+po.litmus generated/aarch64/SB+dmb.st+pola.litmus generated/aarch64/SB+dmb.st+polp.litmus generated/aarch64/SB+dmb.st+polq.litmus generated/aarch64/SB+dmb.st+popa.litmus generated/aarch64/SB+dmb.sts.litmus generated/aarch64/SB+dmb.sy+po.litmus generated/aarch64/SB+dmb.sy+pola.litmus generated/aarch64/SB+dmb.sy+polp.litmus generated/aarch64/SB+dmb.sy+polq.litmus generated/aarch64/SB+dmb.sy+popa.litmus generated/aarch64/SB+dmb.sys.litmus generated/aarch64/SB+po+pola.litmus generated/aarch64/SB+po+polp.litmus generated/aarch64/SB+po+polq.litmus generated/aarch64/SB+po+popa.litmus generated/aarch64/SB+pola+polq.litmus generated/aarch64/SB+polas.litmus generated/aarch64/SB+polp+pola.litmus generated/aarch64/SB+polp+polq.litmus generated/aarch64/SB+polps.litmus generated/aarch64/SB+polqs.litmus generated/aarch64/SB+popa+pola.litmus generated/aarch64/SB+popa+polp.litmus generated/aarch64/SB+popa+polq.litmus generated/aarch64/SB+popas.litmus generated/aarch64/SB+rfi+rfi-addr+rfi-po.litmus generated/aarch64/SB+rfi+rfi-addrs.litmus generated/aarch64/SB+rfi+rfi-dmb.sy+rfi-addr.litmus generated/aarch64/SB+rfi+rfi-dmb.sy+rfi-po.litmus generated/aarch64/SB+rfi+rfi-dmb.sys.litmus generated/aarch64/SB+rfi+rfi-pos.litmus generated/aarch64/SB.litmus generated/aarch64/WRC+addr+dmb.sy.litmus generated/aarch64/WRC+addr+po.litmus generated/aarch64/WRC+addr+poap.litmus generated/aarch64/WRC+addrs.litmus generated/aarch64/WRC+data+addr.litmus generated/aarch64/WRC+data+dmb.sy.litmus generated/aarch64/WRC+data+po.litmus generated/aarch64/WRC+data+poap.litmus generated/aarch64/WRC+dmb.sy+addr.litmus generated/aarch64/WRC+dmb.sy+po.litmus generated/aarch64/WRC+dmb.sy+poap.litmus generated/aarch64/WRC+dmb.sys.litmus generated/aarch64/WRC+po+addr.litmus generated/aarch64/WRC+po+dmb.sy.litmus generated/aarch64/WRC+po+poap.litmus generated/aarch64/WRC+poap+addr.litmus generated/aarch64/WRC+poap+dmb.sy.litmus generated/aarch64/WRC+poap+po.litmus generated/aarch64/WRC+poaps.litmus generated/aarch64/WRC.litmus generated/aarch64/WWC+data+dmb.sy.litmus generated/aarch64/WWC+data+po.litmus generated/aarch64/WWC+dmb.sy+po.litmus generated/aarch64/WWC+dmb.sys.litmus generated/aarch64/WWC+po+dmb.sy.litmus generated/aarch64/WWC.litmus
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
