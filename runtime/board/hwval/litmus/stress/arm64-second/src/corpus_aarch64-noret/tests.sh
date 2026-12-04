#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+cas.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+cas.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+cas.zr-dmb.ld+dmb.sy
"cas.zr; dmb.ld; write || write; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | MOV W2,#2    ;
 CAS WZR,W4,[X1] | STR W2,[X1]  ;
 DMB LD          | DMB SY       ;
 MOV W7,#1       | STR WZR,[X3] ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+cas.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+cas.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+cas.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+cas.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+cas.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+cas.zr-dmb.sy+dmb.sy
"cas.zr; dmb.sy; write || write; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | MOV W2,#2    ;
 CAS WZR,W4,[X1] | STR W2,[X1]  ;
 DMB SY          | DMB SY       ;
 MOV W7,#1       | STR WZR,[X3] ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+cas.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./2+2W+cas.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+cas.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+cas.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+cas.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+cas.zr-dsb.ld+dmb.sy
"cas.zr; dsb.ld; write || write; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | MOV W2,#2    ;
 CAS WZR,W4,[X1] | STR W2,[X1]  ;
 DSB LD          | DMB SY       ;
 MOV W7,#1       | STR WZR,[X3] ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+cas.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+cas.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+cas.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+cas.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+cas.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+cas.zr-po+dmb.sy
"cas.zr; po; write || write; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | MOV W2,#2    ;
 CAS WZR,W4,[X1] | STR W2,[X1]  ;
 MOV W7,#1       | DMB SY       ;
 STR W7,[X3]     | STR WZR,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+cas.zr-po+dmb.sy.t
$KIT_WRAP ./2+2W+cas.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+cas.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+casa.reg-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+casa.reg-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+casa.reg-dmb.ld+dmb.sy
"casa.reg; dmb.ld; write || write; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | MOV W2,#2    ;
 MOV W6,#0       | STR W2,[X1]  ;
 CASA W6,W4,[X1] | DMB SY       ;
 DMB LD          | STR WZR,[X3] ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+casa.reg-dmb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+casa.reg-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+casa.reg-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+casa.reg-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+casa.reg-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+casa.reg-dmb.sy+dmb.sy
"casa.reg; dmb.sy; write || write; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | MOV W2,#2    ;
 MOV W6,#0       | STR W2,[X1]  ;
 CASA W6,W4,[X1] | DMB SY       ;
 DMB SY          | STR WZR,[X3] ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+casa.reg-dmb.sy+dmb.sy.t
$KIT_WRAP ./2+2W+casa.reg-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+casa.reg-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+casa.reg-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+casa.reg-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+casa.reg-dsb.ld+dmb.sy
"casa.reg; dsb.ld; write || write; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | MOV W2,#2    ;
 MOV W6,#0       | STR W2,[X1]  ;
 CASA W6,W4,[X1] | DMB SY       ;
 DSB LD          | STR WZR,[X3] ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+casa.reg-dsb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+casa.reg-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+casa.reg-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+casa.reg-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+casa.reg-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+casa.reg-po+dmb.sy
"casa.reg; po; write || write; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | MOV W2,#2    ;
 MOV W6,#0       | STR W2,[X1]  ;
 CASA W6,W4,[X1] | DMB SY       ;
 MOV W7,#1       | STR WZR,[X3] ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+casa.reg-po+dmb.sy.t
$KIT_WRAP ./2+2W+casa.reg-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+casa.reg-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+casa.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+casa.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+casa.zr-dmb.ld+dmb.sy
"casa.zr; dmb.ld; write || write; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | MOV W2,#2    ;
 CASA WZR,W4,[X1] | STR W2,[X1]  ;
 DMB LD           | DMB SY       ;
 MOV W7,#1        | STR WZR,[X3] ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+casa.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+casa.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+casa.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+casa.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+casa.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+casa.zr-dmb.sy+dmb.sy
"casa.zr; dmb.sy; write || write; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | MOV W2,#2    ;
 CASA WZR,W4,[X1] | STR W2,[X1]  ;
 DMB SY           | DMB SY       ;
 MOV W7,#1        | STR WZR,[X3] ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+casa.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./2+2W+casa.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+casa.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+casa.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+casa.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+casa.zr-dsb.ld+dmb.sy
"casa.zr; dsb.ld; write || write; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | MOV W2,#2    ;
 CASA WZR,W4,[X1] | STR W2,[X1]  ;
 DSB LD           | DMB SY       ;
 MOV W7,#1        | STR WZR,[X3] ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+casa.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+casa.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+casa.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+casa.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+casa.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+casa.zr-po+dmb.sy
"casa.zr; po; write || write; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | MOV W2,#2    ;
 CASA WZR,W4,[X1] | STR W2,[X1]  ;
 MOV W7,#1        | DMB SY       ;
 STR W7,[X3]      | STR WZR,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+casa.zr-po+dmb.sy.t
$KIT_WRAP ./2+2W+casa.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+casa.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sy+dmb.sy-amo.stadd.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+dmb.sy+dmb.sy-amo.stadd.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sy+dmb.sy-amo.stadd

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STR W0,[X3]   ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STADD W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.sy+dmb.sy-amo.stadd.t
$KIT_WRAP ./2+2W+dmb.sy+dmb.sy-amo.stadd.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sy+dmb.sy-amo.stadd.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sy+dmb.sy-amo.stclr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+dmb.sy+dmb.sy-amo.stclr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sy+dmb.sy-amo.stclr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STR W0,[X3]   ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STCLR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.sy+dmb.sy-amo.stclr.t
$KIT_WRAP ./2+2W+dmb.sy+dmb.sy-amo.stclr.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sy+dmb.sy-amo.stclr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sy+dmb.sy-amo.steor.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+dmb.sy+dmb.sy-amo.steor.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sy+dmb.sy-amo.steor

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STR W0,[X3]   ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STEOR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.sy+dmb.sy-amo.steor.t
$KIT_WRAP ./2+2W+dmb.sy+dmb.sy-amo.steor.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sy+dmb.sy-amo.steor.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sy+dmb.sy-amo.stset.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+dmb.sy+dmb.sy-amo.stset.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sy+dmb.sy-amo.stset

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STR W0,[X3]   ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STSET W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.sy+dmb.sy-amo.stset.t
$KIT_WRAP ./2+2W+dmb.sy+dmb.sy-amo.stset.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sy+dmb.sy-amo.stset.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadd.reg-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadd.reg-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadd.reg-dmb.ld+dmb.sy
"ldadd.reg; dmb.ld; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | MOV W2,#2   ;
 LDADD W0,W5,[X1] | STR W2,[X1] ;
 DMB LD           | DMB SY      ;
 MOV W7,#1        | MOV W8,#2   ;
 STR W7,[X3]      | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadd.reg-dmb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+ldadd.reg-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadd.reg-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadd.reg-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadd.reg-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadd.reg-dmb.sy+dmb.sy
"ldadd.reg; dmb.sy; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | MOV W2,#2   ;
 LDADD W0,W5,[X1] | STR W2,[X1] ;
 DMB SY           | DMB SY      ;
 MOV W7,#1        | MOV W8,#2   ;
 STR W7,[X3]      | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadd.reg-dmb.sy+dmb.sy.t
$KIT_WRAP ./2+2W+ldadd.reg-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadd.reg-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadd.reg-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadd.reg-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadd.reg-dsb.ld+dmb.sy
"ldadd.reg; dsb.ld; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | MOV W2,#2   ;
 LDADD W0,W5,[X1] | STR W2,[X1] ;
 DSB LD           | DMB SY      ;
 MOV W7,#1        | MOV W8,#2   ;
 STR W7,[X3]      | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadd.reg-dsb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+ldadd.reg-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadd.reg-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadd.reg-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadd.reg-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadd.reg-po+dmb.sy
"ldadd.reg; po; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | MOV W2,#2   ;
 LDADD W0,W5,[X1] | STR W2,[X1] ;
 MOV W7,#1        | DMB SY      ;
 STR W7,[X3]      | MOV W8,#2   ;
                  | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadd.reg-po+dmb.sy.t
$KIT_WRAP ./2+2W+ldadd.reg-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadd.reg-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadd.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadd.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadd.zr-dmb.ld+dmb.sy
"ldadd.zr; dmb.ld; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | MOV W2,#2   ;
 STADD W0,[X1] | STR W2,[X1] ;
 DMB LD        | DMB SY      ;
 MOV W7,#1     | MOV W8,#2   ;
 STR W7,[X3]   | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadd.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+ldadd.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadd.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadd.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadd.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadd.zr-dmb.sy+dmb.sy
"ldadd.zr; dmb.sy; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | MOV W2,#2   ;
 STADD W0,[X1] | STR W2,[X1] ;
 DMB SY        | DMB SY      ;
 MOV W7,#1     | MOV W8,#2   ;
 STR W7,[X3]   | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadd.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./2+2W+ldadd.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadd.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadd.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadd.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadd.zr-dsb.ld+dmb.sy
"ldadd.zr; dsb.ld; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | MOV W2,#2   ;
 STADD W0,[X1] | STR W2,[X1] ;
 DSB LD        | DMB SY      ;
 MOV W7,#1     | MOV W8,#2   ;
 STR W7,[X3]   | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadd.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+ldadd.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadd.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadd.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadd.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadd.zr-po+dmb.sy
"ldadd.zr; po; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | MOV W2,#2   ;
 STADD W0,[X1] | STR W2,[X1] ;
 MOV W7,#1     | DMB SY      ;
 STR W7,[X3]   | MOV W8,#2   ;
               | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadd.zr-po+dmb.sy.t
$KIT_WRAP ./2+2W+ldadd.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadd.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadda.reg-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadda.reg-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadda.reg-dmb.ld+dmb.sy
"ldadda.reg; dmb.ld; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | MOV W2,#2   ;
 LDADDA W0,W5,[X1] | STR W2,[X1] ;
 DMB LD            | DMB SY      ;
 MOV W7,#1         | MOV W8,#2   ;
 STR W7,[X3]       | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadda.reg-dmb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+ldadda.reg-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadda.reg-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadda.reg-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadda.reg-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadda.reg-dmb.sy+dmb.sy
"ldadda.reg; dmb.sy; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | MOV W2,#2   ;
 LDADDA W0,W5,[X1] | STR W2,[X1] ;
 DMB SY            | DMB SY      ;
 MOV W7,#1         | MOV W8,#2   ;
 STR W7,[X3]       | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadda.reg-dmb.sy+dmb.sy.t
$KIT_WRAP ./2+2W+ldadda.reg-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadda.reg-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadda.reg-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadda.reg-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadda.reg-dsb.ld+dmb.sy
"ldadda.reg; dsb.ld; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | MOV W2,#2   ;
 LDADDA W0,W5,[X1] | STR W2,[X1] ;
 DSB LD            | DMB SY      ;
 MOV W7,#1         | MOV W8,#2   ;
 STR W7,[X3]       | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadda.reg-dsb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+ldadda.reg-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadda.reg-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadda.reg-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadda.reg-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadda.reg-po+dmb.sy
"ldadda.reg; po; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | MOV W2,#2   ;
 LDADDA W0,W5,[X1] | STR W2,[X1] ;
 MOV W7,#1         | DMB SY      ;
 STR W7,[X3]       | MOV W8,#2   ;
                   | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadda.reg-po+dmb.sy.t
$KIT_WRAP ./2+2W+ldadda.reg-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadda.reg-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadda.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadda.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadda.zr-dmb.ld+dmb.sy
"ldadda.zr; dmb.ld; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                 | P1          ;
 MOV W0,#1          | MOV W2,#2   ;
 LDADDA W0,WZR,[X1] | STR W2,[X1] ;
 DMB LD             | DMB SY      ;
 MOV W7,#1          | MOV W8,#2   ;
 STR W7,[X3]        | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadda.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+ldadda.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadda.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadda.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadda.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadda.zr-dmb.sy+dmb.sy
"ldadda.zr; dmb.sy; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                 | P1          ;
 MOV W0,#1          | MOV W2,#2   ;
 LDADDA W0,WZR,[X1] | STR W2,[X1] ;
 DMB SY             | DMB SY      ;
 MOV W7,#1          | MOV W8,#2   ;
 STR W7,[X3]        | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadda.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./2+2W+ldadda.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadda.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadda.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadda.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadda.zr-dsb.ld+dmb.sy
"ldadda.zr; dsb.ld; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                 | P1          ;
 MOV W0,#1          | MOV W2,#2   ;
 LDADDA W0,WZR,[X1] | STR W2,[X1] ;
 DSB LD             | DMB SY      ;
 MOV W7,#1          | MOV W8,#2   ;
 STR W7,[X3]        | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadda.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+ldadda.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadda.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ldadda.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+ldadda.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+ldadda.zr-po+dmb.sy
"ldadda.zr; po; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                 | P1          ;
 MOV W0,#1          | MOV W2,#2   ;
 LDADDA W0,WZR,[X1] | STR W2,[X1] ;
 MOV W7,#1          | DMB SY      ;
 STR W7,[X3]        | MOV W8,#2   ;
                    | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ldadda.zr-po+dmb.sy.t
$KIT_WRAP ./2+2W+ldadda.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ldadda.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+staddl-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+staddl-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+staddl-dmb.ld+dmb.sy
"staddl; dmb.ld; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | MOV W2,#2   ;
 STADDL W0,[X1] | STR W2,[X1] ;
 DMB LD         | DMB SY      ;
 MOV W7,#1      | MOV W8,#2   ;
 STR W7,[X3]    | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+staddl-dmb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+staddl-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+staddl-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+staddl-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+staddl-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+staddl-dmb.sy+dmb.sy
"staddl; dmb.sy; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | MOV W2,#2   ;
 STADDL W0,[X1] | STR W2,[X1] ;
 DMB SY         | DMB SY      ;
 MOV W7,#1      | MOV W8,#2   ;
 STR W7,[X3]    | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+staddl-dmb.sy+dmb.sy.t
$KIT_WRAP ./2+2W+staddl-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+staddl-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+staddl-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+staddl-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+staddl-dsb.ld+dmb.sy
"staddl; dsb.ld; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | MOV W2,#2   ;
 STADDL W0,[X1] | STR W2,[X1] ;
 DSB LD         | DMB SY      ;
 MOV W7,#1      | MOV W8,#2   ;
 STR W7,[X3]    | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+staddl-dsb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+staddl-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+staddl-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+staddl-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+staddl-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+staddl-po+dmb.sy
"staddl; po; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | MOV W2,#2   ;
 STADDL W0,[X1] | STR W2,[X1] ;
 MOV W7,#1      | DMB SY      ;
 STR W7,[X3]    | MOV W8,#2   ;
                | STR W8,[X3] ;

exists ([x]=3 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+staddl-po+dmb.sy.t
$KIT_WRAP ./2+2W+staddl-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+staddl-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+swpa.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+swpa.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+swpa.zr-dmb.ld+dmb.sy
"swpa.zr; dmb.ld; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | MOV W2,#2   ;
 SWPA W0,WZR,[X1] | STR W2,[X1] ;
 DMB LD           | DMB SY      ;
 MOV W7,#1        | MOV W8,#2   ;
 STR W7,[X3]      | STR W8,[X3] ;

exists ([x]=1 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+swpa.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+swpa.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+swpa.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+swpa.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+swpa.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+swpa.zr-dmb.sy+dmb.sy
"swpa.zr; dmb.sy; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | MOV W2,#2   ;
 SWPA W0,WZR,[X1] | STR W2,[X1] ;
 DMB SY           | DMB SY      ;
 MOV W7,#1        | MOV W8,#2   ;
 STR W7,[X3]      | STR W8,[X3] ;

exists ([x]=1 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+swpa.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./2+2W+swpa.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+swpa.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+swpa.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+swpa.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+swpa.zr-dsb.ld+dmb.sy
"swpa.zr; dsb.ld; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | MOV W2,#2   ;
 SWPA W0,WZR,[X1] | STR W2,[X1] ;
 DSB LD           | DMB SY      ;
 MOV W7,#1        | MOV W8,#2   ;
 STR W7,[X3]      | STR W8,[X3] ;

exists ([x]=1 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+swpa.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+swpa.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+swpa.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+swpa.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/2+2W+swpa.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+swpa.zr-po+dmb.sy
"swpa.zr; po; write || write; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | MOV W2,#2   ;
 SWPA W0,WZR,[X1] | STR W2,[X1] ;
 MOV W7,#1        | DMB SY      ;
 STR W7,[X3]      | MOV W8,#2   ;
                  | STR W8,[X3] ;

exists ([x]=1 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+swpa.zr-po+dmb.sy.t
$KIT_WRAP ./2+2W+swpa.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+swpa.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CAS-fail-LB+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/CAS-fail-LB+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CAS-fail-LB+dmb.sy
"CAS with comparand WZR on a location that is never 0 always fails and writes nothing; its read is NoRet"

{
 [x]=1;
 0:X1=x; 0:X3=y; 0:X4=3;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 CAS WZR,W4,[X1] | LDR W0,[X1] ;
 DMB SY          | DMB SY      ;
 MOV W2,#1       | MOV W2,#2   ;
 STR W2,[X3]     | STR W2,[X3] ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat CAS-fail-LB+dmb.sy.t
$KIT_WRAP ./CAS-fail-LB+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: CAS-fail-LB+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CAS-fail-MP+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/CAS-fail-MP+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CAS-fail-MP+dmb.ld
"CASA WZR (failing: y is never 0) then DMB LD then a read: neither the acquire nor DMB LD orders the NoRet read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x; 1:X4=3;
}
 P0          | P1               ;
 MOV W0,#1   | CASA WZR,W4,[X1] ;
 STR W0,[X1] | DMB LD           ;
 DMB SY      | LDR W7,[X3]      ;
 MOV W2,#6   |                  ;
 STR W2,[X3] |                  ;

exists ([y]=6 /\ 1:X7=0)
Generated assembler
EOF
cat CAS-fail-MP+dmb.ld.t
$KIT_WRAP ./CAS-fail-MP+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: CAS-fail-MP+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CAS-fail-SB+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/CAS-fail-SB+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CAS-fail-SB+dmb.sy
"CAS WZR fails (x is 1 or 2, never 0); DMB SY orders the write before it and the read after it"

{
 [x]=1;
 0:X1=x; 0:X3=y; 0:X4=3;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | MOV W0,#1   ;
 STR W0,[X3]     | STR W0,[X1] ;
 CAS WZR,W4,[X1] | DMB SY      ;
 DMB SY          | LDR W2,[X3] ;
 LDR W5,[X3]     |             ;

exists (0:X5=0 /\ 1:X2=1)
Generated assembler
EOF
cat CAS-fail-SB+dmb.sy.t
$KIT_WRAP ./CAS-fail-SB+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: CAS-fail-SB+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CAS-fail-coRR.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/CAS-fail-coRR.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CAS-fail-coRR
"A failing CAS with comparand WZR still reads: a later read of the location is coherence-ordered after it"

{
 [x]=1;
 0:X1=x; 0:X4=3;
 1:X1=x;
}
 P0              | P1          ;
 CAS WZR,W4,[X1] | MOV W2,#2   ;
 LDR W5,[X1]     | STR W2,[X1] ;
 LDR W6,[X1]     |             ;

exists (0:X5=2 /\ 0:X6=1)
Generated assembler
EOF
cat CAS-fail-coRR.t
$KIT_WRAP ./CAS-fail-coRR.exe -q $LITMUSOPTS || echo "KIT: CAS-fail-coRR.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASA-reg-MP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/CASA-reg-MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASA-reg-MP
"Control for CASA-zr-MP: the comparand is a register holding 0, so the read is an acquire"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x; 1:X4=2; 1:X6=0;
}
 P0           | P1              ;
 MOV W0,#1    | CASA W6,W4,[X1] ;
 STR W0,[X1]  | LDR W0,[X3]     ;
 DMB SY       |                 ;
 STR WZR,[X3] |                 ;

exists ([y]=2 /\ 1:X0=0)
Generated assembler
EOF
cat CASA-reg-MP.t
$KIT_WRAP ./CASA-reg-MP.exe -q $LITMUSOPTS || echo "KIT: CASA-reg-MP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASA-zr-MP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/CASA-zr-MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASA-zr-MP
"CASA WZR succeeding on the 0 written after DMB SY: the acquire is dropped (NoRet), so the later read may be stale"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x; 1:X4=2;
}
 P0           | P1               ;
 MOV W0,#1    | CASA WZR,W4,[X1] ;
 STR W0,[X1]  | LDR W0,[X3]      ;
 DMB SY       |                  ;
 STR WZR,[X3] |                  ;

exists ([y]=2 /\ 1:X0=0)
Generated assembler
EOF
cat CASA-zr-MP.t
$KIT_WRAP ./CASA-zr-MP.exe -q $LITMUSOPTS || echo "KIT: CASA-zr-MP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASAL-zr-MP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/CASAL-zr-MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASAL-zr-MP
"CASAL WZR: the read is NoRet, so no acquire and no acquire-release fence after the write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x; 1:X4=2;
}
 P0           | P1                ;
 MOV W0,#1    | CASAL WZR,W4,[X1] ;
 STR W0,[X1]  | LDR W0,[X3]       ;
 DMB SY       |                   ;
 STR WZR,[X3] |                   ;

exists ([y]=2 /\ 1:X0=0)
Generated assembler
EOF
cat CASAL-zr-MP.t
$KIT_WRAP ./CASAL-zr-MP.exe -q $LITMUSOPTS || echo "KIT: CASAL-zr-MP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+cas.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas.zr-dmb.ld+dmb.sy
"cas.zr; dmb.ld; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 CAS WZR,W4,[X1] | DMB SY       ;
 DMB LD          | STR WZR,[X3] ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+cas.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+cas.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+cas.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas.zr-dmb.st+dmb.sy
"cas.zr; dmb.st; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 CAS WZR,W4,[X1] | DMB SY       ;
 DMB ST          | STR WZR,[X3] ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+cas.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+cas.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+cas.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas.zr-dmb.sy+dmb.sy
"cas.zr; dmb.sy; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 CAS WZR,W4,[X1] | DMB SY       ;
 DMB SY          | STR WZR,[X3] ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+cas.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+cas.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+cas.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas.zr-dsb.ld+dmb.sy
"cas.zr; dsb.ld; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 CAS WZR,W4,[X1] | DMB SY       ;
 DSB LD          | STR WZR,[X3] ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+cas.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+cas.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+cas.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas.zr-dsb.sy+dmb.sy
"cas.zr; dsb.sy; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 CAS WZR,W4,[X1] | DMB SY       ;
 DSB SY          | STR WZR,[X3] ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+cas.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+cas.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+cas.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas.zr-po+dmb.sy
"cas.zr; po; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 CAS WZR,W4,[X1] | DMB SY       ;
 MOV W7,#1       | STR WZR,[X3] ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas.zr-po+dmb.sy.t
$KIT_WRAP ./LB+cas.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+cas.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+cas.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas.zr-popl+dmb.sy
"cas.zr; popl; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 CAS WZR,W4,[X1] | DMB SY       ;
 MOV W7,#1       | STR WZR,[X3] ;
 STLR W7,[X3]    |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+cas.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+cas.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.reg-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.reg-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.reg-dmb.ld+dmb.sy
"casa.reg; dmb.ld; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 MOV W6,#0       | DMB SY       ;
 CASA W6,W4,[X1] | STR WZR,[X3] ;
 DMB LD          |              ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.reg-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+casa.reg-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.reg-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.reg-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.reg-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.reg-dmb.st+dmb.sy
"casa.reg; dmb.st; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 MOV W6,#0       | DMB SY       ;
 CASA W6,W4,[X1] | STR WZR,[X3] ;
 DMB ST          |              ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.reg-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+casa.reg-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.reg-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.reg-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.reg-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.reg-dmb.sy+dmb.sy
"casa.reg; dmb.sy; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 MOV W6,#0       | DMB SY       ;
 CASA W6,W4,[X1] | STR WZR,[X3] ;
 DMB SY          |              ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.reg-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+casa.reg-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.reg-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.reg-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.reg-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.reg-dsb.ld+dmb.sy
"casa.reg; dsb.ld; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 MOV W6,#0       | DMB SY       ;
 CASA W6,W4,[X1] | STR WZR,[X3] ;
 DSB LD          |              ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.reg-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+casa.reg-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.reg-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.reg-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.reg-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.reg-dsb.sy+dmb.sy
"casa.reg; dsb.sy; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 MOV W6,#0       | DMB SY       ;
 CASA W6,W4,[X1] | STR WZR,[X3] ;
 DSB SY          |              ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.reg-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+casa.reg-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.reg-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.reg-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.reg-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.reg-po+dmb.sy
"casa.reg; po; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 MOV W6,#0       | DMB SY       ;
 CASA W6,W4,[X1] | STR WZR,[X3] ;
 MOV W7,#1       |              ;
 STR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.reg-po+dmb.sy.t
$KIT_WRAP ./LB+casa.reg-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.reg-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.reg-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.reg-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.reg-popl+dmb.sy
"casa.reg; popl; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1           ;
 MOV W4,#3       | LDR W0,[X1]  ;
 MOV W6,#0       | DMB SY       ;
 CASA W6,W4,[X1] | STR WZR,[X3] ;
 MOV W7,#1       |              ;
 STLR W7,[X3]    |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.reg-popl+dmb.sy.t
$KIT_WRAP ./LB+casa.reg-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.reg-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.zr-dmb.ld+dmb.sy
"casa.zr; dmb.ld; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASA WZR,W4,[X1] | DMB SY       ;
 DMB LD           | STR WZR,[X3] ;
 MOV W7,#1        |              ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+casa.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.zr-dmb.st+dmb.sy
"casa.zr; dmb.st; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASA WZR,W4,[X1] | DMB SY       ;
 DMB ST           | STR WZR,[X3] ;
 MOV W7,#1        |              ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+casa.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.zr-dmb.sy+dmb.sy
"casa.zr; dmb.sy; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASA WZR,W4,[X1] | DMB SY       ;
 DMB SY           | STR WZR,[X3] ;
 MOV W7,#1        |              ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+casa.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.zr-dsb.ld+dmb.sy
"casa.zr; dsb.ld; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASA WZR,W4,[X1] | DMB SY       ;
 DSB LD           | STR WZR,[X3] ;
 MOV W7,#1        |              ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+casa.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.zr-dsb.sy+dmb.sy
"casa.zr; dsb.sy; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASA WZR,W4,[X1] | DMB SY       ;
 DSB SY           | STR WZR,[X3] ;
 MOV W7,#1        |              ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+casa.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.zr-po+dmb.sy
"casa.zr; po; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASA WZR,W4,[X1] | DMB SY       ;
 MOV W7,#1        | STR WZR,[X3] ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.zr-po+dmb.sy.t
$KIT_WRAP ./LB+casa.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casa.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa.zr-popl+dmb.sy
"casa.zr; popl; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASA WZR,W4,[X1] | DMB SY       ;
 MOV W7,#1        | STR WZR,[X3] ;
 STLR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+casa.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casa.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casal.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casal.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casal.zr-dmb.ld+dmb.sy
"casal.zr; dmb.ld; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1           ;
 MOV W4,#3         | LDR W0,[X1]  ;
 CASAL WZR,W4,[X1] | DMB SY       ;
 DMB LD            | STR WZR,[X3] ;
 MOV W7,#1         |              ;
 STR W7,[X3]       |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casal.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+casal.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casal.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casal.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casal.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casal.zr-dmb.st+dmb.sy
"casal.zr; dmb.st; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1           ;
 MOV W4,#3         | LDR W0,[X1]  ;
 CASAL WZR,W4,[X1] | DMB SY       ;
 DMB ST            | STR WZR,[X3] ;
 MOV W7,#1         |              ;
 STR W7,[X3]       |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casal.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+casal.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casal.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casal.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casal.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casal.zr-dmb.sy+dmb.sy
"casal.zr; dmb.sy; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1           ;
 MOV W4,#3         | LDR W0,[X1]  ;
 CASAL WZR,W4,[X1] | DMB SY       ;
 DMB SY            | STR WZR,[X3] ;
 MOV W7,#1         |              ;
 STR W7,[X3]       |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casal.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+casal.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casal.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casal.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casal.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casal.zr-dsb.ld+dmb.sy
"casal.zr; dsb.ld; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1           ;
 MOV W4,#3         | LDR W0,[X1]  ;
 CASAL WZR,W4,[X1] | DMB SY       ;
 DSB LD            | STR WZR,[X3] ;
 MOV W7,#1         |              ;
 STR W7,[X3]       |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casal.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+casal.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casal.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casal.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casal.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casal.zr-dsb.sy+dmb.sy
"casal.zr; dsb.sy; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1           ;
 MOV W4,#3         | LDR W0,[X1]  ;
 CASAL WZR,W4,[X1] | DMB SY       ;
 DSB SY            | STR WZR,[X3] ;
 MOV W7,#1         |              ;
 STR W7,[X3]       |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casal.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+casal.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casal.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casal.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casal.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casal.zr-po+dmb.sy
"casal.zr; po; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1           ;
 MOV W4,#3         | LDR W0,[X1]  ;
 CASAL WZR,W4,[X1] | DMB SY       ;
 MOV W7,#1         | STR WZR,[X3] ;
 STR W7,[X3]       |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casal.zr-po+dmb.sy.t
$KIT_WRAP ./LB+casal.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casal.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casal.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casal.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casal.zr-popl+dmb.sy
"casal.zr; popl; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1           ;
 MOV W4,#3         | LDR W0,[X1]  ;
 CASAL WZR,W4,[X1] | DMB SY       ;
 MOV W7,#1         | STR WZR,[X3] ;
 STLR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casal.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+casal.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casal.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casl.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casl.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casl.zr-dmb.ld+dmb.sy
"casl.zr; dmb.ld; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASL WZR,W4,[X1] | DMB SY       ;
 DMB LD           | STR WZR,[X3] ;
 MOV W7,#1        |              ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casl.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+casl.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casl.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casl.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casl.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casl.zr-dmb.st+dmb.sy
"casl.zr; dmb.st; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASL WZR,W4,[X1] | DMB SY       ;
 DMB ST           | STR WZR,[X3] ;
 MOV W7,#1        |              ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casl.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+casl.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casl.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casl.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casl.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casl.zr-dmb.sy+dmb.sy
"casl.zr; dmb.sy; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASL WZR,W4,[X1] | DMB SY       ;
 DMB SY           | STR WZR,[X3] ;
 MOV W7,#1        |              ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casl.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+casl.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casl.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casl.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casl.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casl.zr-dsb.ld+dmb.sy
"casl.zr; dsb.ld; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASL WZR,W4,[X1] | DMB SY       ;
 DSB LD           | STR WZR,[X3] ;
 MOV W7,#1        |              ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casl.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+casl.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casl.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casl.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casl.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casl.zr-dsb.sy+dmb.sy
"casl.zr; dsb.sy; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASL WZR,W4,[X1] | DMB SY       ;
 DSB SY           | STR WZR,[X3] ;
 MOV W7,#1        |              ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casl.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+casl.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casl.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casl.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casl.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casl.zr-po+dmb.sy
"casl.zr; po; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASL WZR,W4,[X1] | DMB SY       ;
 MOV W7,#1        | STR WZR,[X3] ;
 STR W7,[X3]      |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casl.zr-po+dmb.sy.t
$KIT_WRAP ./LB+casl.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casl.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casl.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+casl.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casl.zr-popl+dmb.sy
"casl.zr; popl; write || read; DMB SY; write"

{
 [x]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1           ;
 MOV W4,#3        | LDR W0,[X1]  ;
 CASL WZR,W4,[X1] | DMB SY       ;
 MOV W7,#1        | STR WZR,[X3] ;
 STLR W7,[X3]     |              ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casl.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+casl.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+casl.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stadd-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stadd-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stadd-dmb.ld

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STADD W1,[X3] ;
 MOV W2,#1   | DMB LD        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stadd-dmb.ld.t
$KIT_WRAP ./LB+dmb.sy+amo.stadd-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stadd-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stadd-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stadd-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stadd-dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STADD W1,[X3] ;
 MOV W2,#1   | DMB SY        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stadd-dmb.sy.t
$KIT_WRAP ./LB+dmb.sy+amo.stadd-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stadd-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stadd-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stadd-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stadd-dsb.ld

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STADD W1,[X3] ;
 MOV W2,#1   | DSB LD        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stadd-dsb.ld.t
$KIT_WRAP ./LB+dmb.sy+amo.stadd-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stadd-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stadd-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stadd-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stadd-dsb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STADD W1,[X3] ;
 MOV W2,#1   | DSB SY        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stadd-dsb.sy.t
$KIT_WRAP ./LB+dmb.sy+amo.stadd-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stadd-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stadd-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stadd-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stadd-po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STADD W1,[X3] ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stadd-po.t
$KIT_WRAP ./LB+dmb.sy+amo.stadd-po.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stadd-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stadd-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stadd-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stadd-popl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STADD W1,[X3] ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STLR W2,[X0]  ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stadd-popl.t
$KIT_WRAP ./LB+dmb.sy+amo.stadd-popl.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stadd-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stclr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stclr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stclr-dmb.ld

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STCLR W1,[X3] ;
 MOV W2,#1   | DMB LD        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=1 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stclr-dmb.ld.t
$KIT_WRAP ./LB+dmb.sy+amo.stclr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stclr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stclr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stclr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stclr-dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STCLR W1,[X3] ;
 MOV W2,#1   | DMB SY        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=1 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stclr-dmb.sy.t
$KIT_WRAP ./LB+dmb.sy+amo.stclr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stclr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stclr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stclr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stclr-dsb.ld

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STCLR W1,[X3] ;
 MOV W2,#1   | DSB LD        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=1 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stclr-dsb.ld.t
$KIT_WRAP ./LB+dmb.sy+amo.stclr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stclr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stclr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stclr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stclr-dsb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STCLR W1,[X3] ;
 MOV W2,#1   | DSB SY        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=1 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stclr-dsb.sy.t
$KIT_WRAP ./LB+dmb.sy+amo.stclr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stclr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stclr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stclr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stclr-po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STCLR W1,[X3] ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X0]   ;

exists ([y]=1 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stclr-po.t
$KIT_WRAP ./LB+dmb.sy+amo.stclr-po.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stclr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stclr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stclr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stclr-popl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STCLR W1,[X3] ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STLR W2,[X0]  ;

exists ([y]=1 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stclr-popl.t
$KIT_WRAP ./LB+dmb.sy+amo.stclr-popl.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stclr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.steor-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.steor-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.steor-dmb.ld

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STEOR W1,[X3] ;
 MOV W2,#1   | DMB LD        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.steor-dmb.ld.t
$KIT_WRAP ./LB+dmb.sy+amo.steor-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.steor-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.steor-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.steor-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.steor-dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STEOR W1,[X3] ;
 MOV W2,#1   | DMB SY        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.steor-dmb.sy.t
$KIT_WRAP ./LB+dmb.sy+amo.steor-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.steor-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.steor-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.steor-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.steor-dsb.ld

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STEOR W1,[X3] ;
 MOV W2,#1   | DSB LD        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.steor-dsb.ld.t
$KIT_WRAP ./LB+dmb.sy+amo.steor-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.steor-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.steor-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.steor-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.steor-dsb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STEOR W1,[X3] ;
 MOV W2,#1   | DSB SY        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.steor-dsb.sy.t
$KIT_WRAP ./LB+dmb.sy+amo.steor-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.steor-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.steor-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.steor-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.steor-po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STEOR W1,[X3] ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.steor-po.t
$KIT_WRAP ./LB+dmb.sy+amo.steor-po.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.steor-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.steor-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.steor-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.steor-popl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STEOR W1,[X3] ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STLR W2,[X0]  ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.steor-popl.t
$KIT_WRAP ./LB+dmb.sy+amo.steor-popl.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.steor-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stset-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stset-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stset-dmb.ld

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STSET W1,[X3] ;
 MOV W2,#1   | DMB LD        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stset-dmb.ld.t
$KIT_WRAP ./LB+dmb.sy+amo.stset-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stset-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stset-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stset-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stset-dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STSET W1,[X3] ;
 MOV W2,#1   | DMB SY        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stset-dmb.sy.t
$KIT_WRAP ./LB+dmb.sy+amo.stset-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stset-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stset-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stset-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stset-dsb.ld

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STSET W1,[X3] ;
 MOV W2,#1   | DSB LD        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stset-dsb.ld.t
$KIT_WRAP ./LB+dmb.sy+amo.stset-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stset-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stset-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stset-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stset-dsb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STSET W1,[X3] ;
 MOV W2,#1   | DSB SY        ;
 STR W2,[X3] | MOV W2,#1     ;
             | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stset-dsb.sy.t
$KIT_WRAP ./LB+dmb.sy+amo.stset-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stset-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stset-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stset-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stset-po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STSET W1,[X3] ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X0]   ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stset-po.t
$KIT_WRAP ./LB+dmb.sy+amo.stset-po.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stset-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+amo.stset-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+dmb.sy+amo.stset-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+amo.stset-popl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | MOV W1,#2     ;
 DMB SY      | STSET W1,[X3] ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STLR W2,[X0]  ;

exists ([y]=3 /\ 0:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+amo.stset-popl.t
$KIT_WRAP ./LB+dmb.sy+amo.stset-popl.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+amo.stset-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.reg-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.reg-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.reg-dmb.ld+dmb.sy
"ldadd.reg; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 LDADD W0,W5,[X1] | DMB SY      ;
 DMB LD           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.reg-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldadd.reg-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.reg-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.reg-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.reg-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.reg-dmb.st+dmb.sy
"ldadd.reg; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 LDADD W0,W5,[X1] | DMB SY      ;
 DMB ST           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.reg-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+ldadd.reg-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.reg-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.reg-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.reg-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.reg-dmb.sy+dmb.sy
"ldadd.reg; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 LDADD W0,W5,[X1] | DMB SY      ;
 DMB SY           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.reg-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldadd.reg-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.reg-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.reg-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.reg-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.reg-dsb.ld+dmb.sy
"ldadd.reg; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 LDADD W0,W5,[X1] | DMB SY      ;
 DSB LD           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.reg-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldadd.reg-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.reg-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.reg-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.reg-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.reg-dsb.sy+dmb.sy
"ldadd.reg; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 LDADD W0,W5,[X1] | DMB SY      ;
 DSB SY           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.reg-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldadd.reg-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.reg-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.reg-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.reg-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.reg-po+dmb.sy
"ldadd.reg; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 LDADD W0,W5,[X1] | DMB SY      ;
 MOV W7,#1        | MOV W2,#2   ;
 STR W7,[X3]      | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.reg-po+dmb.sy.t
$KIT_WRAP ./LB+ldadd.reg-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.reg-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.reg-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.reg-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.reg-popl+dmb.sy
"ldadd.reg; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 LDADD W0,W5,[X1] | DMB SY      ;
 MOV W7,#1        | MOV W2,#2   ;
 STLR W7,[X3]     | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.reg-popl+dmb.sy.t
$KIT_WRAP ./LB+ldadd.reg-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.reg-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.zr-dmb.ld+dmb.sy
"ldadd.zr; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STADD W0,[X1] | DMB SY      ;
 DMB LD        | MOV W2,#2   ;
 MOV W7,#1     | STR W2,[X3] ;
 STR W7,[X3]   |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldadd.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.zr-dmb.st+dmb.sy
"ldadd.zr; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STADD W0,[X1] | DMB SY      ;
 DMB ST        | MOV W2,#2   ;
 MOV W7,#1     | STR W2,[X3] ;
 STR W7,[X3]   |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+ldadd.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.zr-dmb.sy+dmb.sy
"ldadd.zr; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STADD W0,[X1] | DMB SY      ;
 DMB SY        | MOV W2,#2   ;
 MOV W7,#1     | STR W2,[X3] ;
 STR W7,[X3]   |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldadd.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.zr-dsb.ld+dmb.sy
"ldadd.zr; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STADD W0,[X1] | DMB SY      ;
 DSB LD        | MOV W2,#2   ;
 MOV W7,#1     | STR W2,[X3] ;
 STR W7,[X3]   |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldadd.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.zr-dsb.sy+dmb.sy
"ldadd.zr; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STADD W0,[X1] | DMB SY      ;
 DSB SY        | MOV W2,#2   ;
 MOV W7,#1     | STR W2,[X3] ;
 STR W7,[X3]   |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldadd.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.zr-po+dmb.sy
"ldadd.zr; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STADD W0,[X1] | DMB SY      ;
 MOV W7,#1     | MOV W2,#2   ;
 STR W7,[X3]   | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.zr-po+dmb.sy.t
$KIT_WRAP ./LB+ldadd.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadd.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadd.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadd.zr-popl+dmb.sy
"ldadd.zr; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STADD W0,[X1] | DMB SY      ;
 MOV W7,#1     | MOV W2,#2   ;
 STLR W7,[X3]  | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadd.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+ldadd.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadd.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.reg-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.reg-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.reg-dmb.ld+dmb.sy
"ldadda.reg; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 LDADDA W0,W5,[X1] | DMB SY      ;
 DMB LD            | MOV W2,#2   ;
 MOV W7,#1         | STR W2,[X3] ;
 STR W7,[X3]       |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.reg-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldadda.reg-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.reg-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.reg-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.reg-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.reg-dmb.st+dmb.sy
"ldadda.reg; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 LDADDA W0,W5,[X1] | DMB SY      ;
 DMB ST            | MOV W2,#2   ;
 MOV W7,#1         | STR W2,[X3] ;
 STR W7,[X3]       |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.reg-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+ldadda.reg-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.reg-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.reg-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.reg-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.reg-dmb.sy+dmb.sy
"ldadda.reg; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 LDADDA W0,W5,[X1] | DMB SY      ;
 DMB SY            | MOV W2,#2   ;
 MOV W7,#1         | STR W2,[X3] ;
 STR W7,[X3]       |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.reg-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldadda.reg-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.reg-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.reg-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.reg-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.reg-dsb.ld+dmb.sy
"ldadda.reg; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 LDADDA W0,W5,[X1] | DMB SY      ;
 DSB LD            | MOV W2,#2   ;
 MOV W7,#1         | STR W2,[X3] ;
 STR W7,[X3]       |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.reg-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldadda.reg-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.reg-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.reg-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.reg-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.reg-dsb.sy+dmb.sy
"ldadda.reg; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 LDADDA W0,W5,[X1] | DMB SY      ;
 DSB SY            | MOV W2,#2   ;
 MOV W7,#1         | STR W2,[X3] ;
 STR W7,[X3]       |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.reg-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldadda.reg-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.reg-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.reg-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.reg-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.reg-po+dmb.sy
"ldadda.reg; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 LDADDA W0,W5,[X1] | DMB SY      ;
 MOV W7,#1         | MOV W2,#2   ;
 STR W7,[X3]       | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.reg-po+dmb.sy.t
$KIT_WRAP ./LB+ldadda.reg-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.reg-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.reg-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.reg-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.reg-popl+dmb.sy
"ldadda.reg; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 LDADDA W0,W5,[X1] | DMB SY      ;
 MOV W7,#1         | MOV W2,#2   ;
 STLR W7,[X3]      | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.reg-popl+dmb.sy.t
$KIT_WRAP ./LB+ldadda.reg-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.reg-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.zr-dmb.ld+dmb.sy
"ldadda.zr; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                 | P1          ;
 MOV W0,#1          | LDR W0,[X1] ;
 LDADDA W0,WZR,[X1] | DMB SY      ;
 DMB LD             | MOV W2,#2   ;
 MOV W7,#1          | STR W2,[X3] ;
 STR W7,[X3]        |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldadda.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.zr-dmb.st+dmb.sy
"ldadda.zr; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                 | P1          ;
 MOV W0,#1          | LDR W0,[X1] ;
 LDADDA W0,WZR,[X1] | DMB SY      ;
 DMB ST             | MOV W2,#2   ;
 MOV W7,#1          | STR W2,[X3] ;
 STR W7,[X3]        |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+ldadda.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.zr-dmb.sy+dmb.sy
"ldadda.zr; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                 | P1          ;
 MOV W0,#1          | LDR W0,[X1] ;
 LDADDA W0,WZR,[X1] | DMB SY      ;
 DMB SY             | MOV W2,#2   ;
 MOV W7,#1          | STR W2,[X3] ;
 STR W7,[X3]        |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldadda.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.zr-dsb.ld+dmb.sy
"ldadda.zr; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                 | P1          ;
 MOV W0,#1          | LDR W0,[X1] ;
 LDADDA W0,WZR,[X1] | DMB SY      ;
 DSB LD             | MOV W2,#2   ;
 MOV W7,#1          | STR W2,[X3] ;
 STR W7,[X3]        |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldadda.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.zr-dsb.sy+dmb.sy
"ldadda.zr; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                 | P1          ;
 MOV W0,#1          | LDR W0,[X1] ;
 LDADDA W0,WZR,[X1] | DMB SY      ;
 DSB SY             | MOV W2,#2   ;
 MOV W7,#1          | STR W2,[X3] ;
 STR W7,[X3]        |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldadda.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.zr-po+dmb.sy
"ldadda.zr; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                 | P1          ;
 MOV W0,#1          | LDR W0,[X1] ;
 LDADDA W0,WZR,[X1] | DMB SY      ;
 MOV W7,#1          | MOV W2,#2   ;
 STR W7,[X3]        | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.zr-po+dmb.sy.t
$KIT_WRAP ./LB+ldadda.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldadda.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldadda.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldadda.zr-popl+dmb.sy
"ldadda.zr; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                 | P1          ;
 MOV W0,#1          | LDR W0,[X1] ;
 LDADDA W0,WZR,[X1] | DMB SY      ;
 MOV W7,#1          | MOV W2,#2   ;
 STLR W7,[X3]       | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldadda.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+ldadda.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldadda.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddal.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddal.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddal.zr-dmb.ld+dmb.sy
"ldaddal.zr; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                  | P1          ;
 MOV W0,#1           | LDR W0,[X1] ;
 LDADDAL W0,WZR,[X1] | DMB SY      ;
 DMB LD              | MOV W2,#2   ;
 MOV W7,#1           | STR W2,[X3] ;
 STR W7,[X3]         |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddal.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldaddal.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddal.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddal.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddal.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddal.zr-dmb.st+dmb.sy
"ldaddal.zr; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                  | P1          ;
 MOV W0,#1           | LDR W0,[X1] ;
 LDADDAL W0,WZR,[X1] | DMB SY      ;
 DMB ST              | MOV W2,#2   ;
 MOV W7,#1           | STR W2,[X3] ;
 STR W7,[X3]         |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddal.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+ldaddal.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddal.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddal.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddal.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddal.zr-dmb.sy+dmb.sy
"ldaddal.zr; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                  | P1          ;
 MOV W0,#1           | LDR W0,[X1] ;
 LDADDAL W0,WZR,[X1] | DMB SY      ;
 DMB SY              | MOV W2,#2   ;
 MOV W7,#1           | STR W2,[X3] ;
 STR W7,[X3]         |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddal.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldaddal.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddal.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddal.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddal.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddal.zr-dsb.ld+dmb.sy
"ldaddal.zr; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                  | P1          ;
 MOV W0,#1           | LDR W0,[X1] ;
 LDADDAL W0,WZR,[X1] | DMB SY      ;
 DSB LD              | MOV W2,#2   ;
 MOV W7,#1           | STR W2,[X3] ;
 STR W7,[X3]         |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddal.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldaddal.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddal.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddal.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddal.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddal.zr-dsb.sy+dmb.sy
"ldaddal.zr; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                  | P1          ;
 MOV W0,#1           | LDR W0,[X1] ;
 LDADDAL W0,WZR,[X1] | DMB SY      ;
 DSB SY              | MOV W2,#2   ;
 MOV W7,#1           | STR W2,[X3] ;
 STR W7,[X3]         |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddal.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldaddal.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddal.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddal.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddal.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddal.zr-po+dmb.sy
"ldaddal.zr; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                  | P1          ;
 MOV W0,#1           | LDR W0,[X1] ;
 LDADDAL W0,WZR,[X1] | DMB SY      ;
 MOV W7,#1           | MOV W2,#2   ;
 STR W7,[X3]         | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddal.zr-po+dmb.sy.t
$KIT_WRAP ./LB+ldaddal.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddal.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddal.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddal.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddal.zr-popl+dmb.sy
"ldaddal.zr; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                  | P1          ;
 MOV W0,#1           | LDR W0,[X1] ;
 LDADDAL W0,WZR,[X1] | DMB SY      ;
 MOV W7,#1           | MOV W2,#2   ;
 STLR W7,[X3]        | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddal.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+ldaddal.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddal.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddl.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddl.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddl.zr-dmb.ld+dmb.sy
"ldaddl.zr; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 DMB LD         | MOV W2,#2   ;
 MOV W7,#1      | STR W2,[X3] ;
 STR W7,[X3]    |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddl.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldaddl.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddl.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddl.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddl.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddl.zr-dmb.st+dmb.sy
"ldaddl.zr; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 DMB ST         | MOV W2,#2   ;
 MOV W7,#1      | STR W2,[X3] ;
 STR W7,[X3]    |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddl.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+ldaddl.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddl.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddl.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddl.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddl.zr-dmb.sy+dmb.sy
"ldaddl.zr; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 DMB SY         | MOV W2,#2   ;
 MOV W7,#1      | STR W2,[X3] ;
 STR W7,[X3]    |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddl.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldaddl.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddl.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddl.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddl.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddl.zr-dsb.ld+dmb.sy
"ldaddl.zr; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 DSB LD         | MOV W2,#2   ;
 MOV W7,#1      | STR W2,[X3] ;
 STR W7,[X3]    |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddl.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldaddl.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddl.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddl.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddl.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddl.zr-dsb.sy+dmb.sy
"ldaddl.zr; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 DSB SY         | MOV W2,#2   ;
 MOV W7,#1      | STR W2,[X3] ;
 STR W7,[X3]    |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddl.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldaddl.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddl.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddl.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddl.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddl.zr-po+dmb.sy
"ldaddl.zr; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 MOV W7,#1      | MOV W2,#2   ;
 STR W7,[X3]    | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddl.zr-po+dmb.sy.t
$KIT_WRAP ./LB+ldaddl.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddl.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldaddl.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldaddl.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldaddl.zr-popl+dmb.sy
"ldaddl.zr; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 MOV W7,#1      | MOV W2,#2   ;
 STLR W7,[X3]   | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldaddl.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+ldaddl.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldaddl.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldclr.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldclr.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldclr.zr-dmb.ld+dmb.sy
"ldclr.zr; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STCLR W0,[X1] | DMB SY      ;
 DMB LD        | MOV W2,#3   ;
 MOV W7,#1     | STR W2,[X3] ;
 STR W7,[X3]   |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldclr.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldclr.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldclr.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldclr.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldclr.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldclr.zr-dmb.st+dmb.sy
"ldclr.zr; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STCLR W0,[X1] | DMB SY      ;
 DMB ST        | MOV W2,#3   ;
 MOV W7,#1     | STR W2,[X3] ;
 STR W7,[X3]   |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldclr.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+ldclr.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldclr.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldclr.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldclr.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldclr.zr-dmb.sy+dmb.sy
"ldclr.zr; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STCLR W0,[X1] | DMB SY      ;
 DMB SY        | MOV W2,#3   ;
 MOV W7,#1     | STR W2,[X3] ;
 STR W7,[X3]   |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldclr.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldclr.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldclr.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldclr.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldclr.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldclr.zr-dsb.ld+dmb.sy
"ldclr.zr; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STCLR W0,[X1] | DMB SY      ;
 DSB LD        | MOV W2,#3   ;
 MOV W7,#1     | STR W2,[X3] ;
 STR W7,[X3]   |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldclr.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+ldclr.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldclr.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldclr.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldclr.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldclr.zr-dsb.sy+dmb.sy
"ldclr.zr; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STCLR W0,[X1] | DMB SY      ;
 DSB SY        | MOV W2,#3   ;
 MOV W7,#1     | STR W2,[X3] ;
 STR W7,[X3]   |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldclr.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+ldclr.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldclr.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldclr.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldclr.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldclr.zr-po+dmb.sy
"ldclr.zr; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STCLR W0,[X1] | DMB SY      ;
 MOV W7,#1     | MOV W2,#3   ;
 STR W7,[X3]   | STR W2,[X3] ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldclr.zr-po+dmb.sy.t
$KIT_WRAP ./LB+ldclr.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldclr.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldclr.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+ldclr.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldclr.zr-popl+dmb.sy
"ldclr.zr; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0            | P1          ;
 MOV W0,#1     | LDR W0,[X1] ;
 STCLR W0,[X1] | DMB SY      ;
 MOV W7,#1     | MOV W2,#3   ;
 STLR W7,[X3]  | STR W2,[X3] ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ldclr.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+ldclr.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+ldclr.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+staddl-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+staddl-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+staddl-dmb.ld+dmb.sy
"staddl; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 DMB LD         | MOV W2,#2   ;
 MOV W7,#1      | STR W2,[X3] ;
 STR W7,[X3]    |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+staddl-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+staddl-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+staddl-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+staddl-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+staddl-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+staddl-dmb.st+dmb.sy
"staddl; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 DMB ST         | MOV W2,#2   ;
 MOV W7,#1      | STR W2,[X3] ;
 STR W7,[X3]    |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+staddl-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+staddl-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+staddl-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+staddl-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+staddl-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+staddl-dmb.sy+dmb.sy
"staddl; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 DMB SY         | MOV W2,#2   ;
 MOV W7,#1      | STR W2,[X3] ;
 STR W7,[X3]    |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+staddl-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+staddl-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+staddl-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+staddl-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+staddl-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+staddl-dsb.ld+dmb.sy
"staddl; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 DSB LD         | MOV W2,#2   ;
 MOV W7,#1      | STR W2,[X3] ;
 STR W7,[X3]    |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+staddl-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+staddl-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+staddl-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+staddl-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+staddl-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+staddl-dsb.sy+dmb.sy
"staddl; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 DSB SY         | MOV W2,#2   ;
 MOV W7,#1      | STR W2,[X3] ;
 STR W7,[X3]    |             ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+staddl-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+staddl-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+staddl-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+staddl-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+staddl-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+staddl-po+dmb.sy
"staddl; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 MOV W7,#1      | MOV W2,#2   ;
 STR W7,[X3]    | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+staddl-po+dmb.sy.t
$KIT_WRAP ./LB+staddl-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+staddl-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+staddl-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+staddl-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+staddl-popl+dmb.sy
"staddl; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X1] ;
 STADDL W0,[X1] | DMB SY      ;
 MOV W7,#1      | MOV W2,#2   ;
 STLR W7,[X3]   | STR W2,[X3] ;

exists ([x]=3 /\ 1:X0=1)
Generated assembler
EOF
cat LB+staddl-popl+dmb.sy.t
$KIT_WRAP ./LB+staddl-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+staddl-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swp.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swp.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swp.zr-dmb.ld+dmb.sy
"swp.zr; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWP W0,WZR,[X1] | DMB SY      ;
 DMB LD          | MOV W2,#2   ;
 MOV W7,#1       | STR W2,[X3] ;
 STR W7,[X3]     |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swp.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+swp.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swp.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swp.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swp.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swp.zr-dmb.st+dmb.sy
"swp.zr; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWP W0,WZR,[X1] | DMB SY      ;
 DMB ST          | MOV W2,#2   ;
 MOV W7,#1       | STR W2,[X3] ;
 STR W7,[X3]     |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swp.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+swp.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swp.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swp.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swp.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swp.zr-dmb.sy+dmb.sy
"swp.zr; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWP W0,WZR,[X1] | DMB SY      ;
 DMB SY          | MOV W2,#2   ;
 MOV W7,#1       | STR W2,[X3] ;
 STR W7,[X3]     |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swp.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+swp.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swp.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swp.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swp.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swp.zr-dsb.ld+dmb.sy
"swp.zr; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWP W0,WZR,[X1] | DMB SY      ;
 DSB LD          | MOV W2,#2   ;
 MOV W7,#1       | STR W2,[X3] ;
 STR W7,[X3]     |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swp.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+swp.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swp.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swp.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swp.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swp.zr-dsb.sy+dmb.sy
"swp.zr; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWP W0,WZR,[X1] | DMB SY      ;
 DSB SY          | MOV W2,#2   ;
 MOV W7,#1       | STR W2,[X3] ;
 STR W7,[X3]     |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swp.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+swp.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swp.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swp.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swp.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swp.zr-po+dmb.sy
"swp.zr; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWP W0,WZR,[X1] | DMB SY      ;
 MOV W7,#1       | MOV W2,#2   ;
 STR W7,[X3]     | STR W2,[X3] ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swp.zr-po+dmb.sy.t
$KIT_WRAP ./LB+swp.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swp.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swp.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swp.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swp.zr-popl+dmb.sy
"swp.zr; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWP W0,WZR,[X1] | DMB SY      ;
 MOV W7,#1       | MOV W2,#2   ;
 STLR W7,[X3]    | STR W2,[X3] ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swp.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+swp.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swp.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.reg-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.reg-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.reg-dmb.ld+dmb.sy
"swpa.reg; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWPA W0,W5,[X1] | DMB SY      ;
 DMB LD          | MOV W2,#2   ;
 MOV W7,#1       | STR W2,[X3] ;
 STR W7,[X3]     |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.reg-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+swpa.reg-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.reg-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.reg-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.reg-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.reg-dmb.st+dmb.sy
"swpa.reg; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWPA W0,W5,[X1] | DMB SY      ;
 DMB ST          | MOV W2,#2   ;
 MOV W7,#1       | STR W2,[X3] ;
 STR W7,[X3]     |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.reg-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+swpa.reg-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.reg-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.reg-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.reg-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.reg-dmb.sy+dmb.sy
"swpa.reg; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWPA W0,W5,[X1] | DMB SY      ;
 DMB SY          | MOV W2,#2   ;
 MOV W7,#1       | STR W2,[X3] ;
 STR W7,[X3]     |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.reg-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+swpa.reg-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.reg-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.reg-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.reg-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.reg-dsb.ld+dmb.sy
"swpa.reg; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWPA W0,W5,[X1] | DMB SY      ;
 DSB LD          | MOV W2,#2   ;
 MOV W7,#1       | STR W2,[X3] ;
 STR W7,[X3]     |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.reg-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+swpa.reg-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.reg-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.reg-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.reg-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.reg-dsb.sy+dmb.sy
"swpa.reg; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWPA W0,W5,[X1] | DMB SY      ;
 DSB SY          | MOV W2,#2   ;
 MOV W7,#1       | STR W2,[X3] ;
 STR W7,[X3]     |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.reg-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+swpa.reg-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.reg-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.reg-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.reg-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.reg-po+dmb.sy
"swpa.reg; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWPA W0,W5,[X1] | DMB SY      ;
 MOV W7,#1       | MOV W2,#2   ;
 STR W7,[X3]     | STR W2,[X3] ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.reg-po+dmb.sy.t
$KIT_WRAP ./LB+swpa.reg-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.reg-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.reg-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.reg-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.reg-popl+dmb.sy
"swpa.reg; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X1] ;
 SWPA W0,W5,[X1] | DMB SY      ;
 MOV W7,#1       | MOV W2,#2   ;
 STLR W7,[X3]    | STR W2,[X3] ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.reg-popl+dmb.sy.t
$KIT_WRAP ./LB+swpa.reg-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.reg-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.zr-dmb.ld+dmb.sy
"swpa.zr; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPA W0,WZR,[X1] | DMB SY      ;
 DMB LD           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+swpa.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.zr-dmb.st+dmb.sy
"swpa.zr; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPA W0,WZR,[X1] | DMB SY      ;
 DMB ST           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+swpa.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.zr-dmb.sy+dmb.sy
"swpa.zr; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPA W0,WZR,[X1] | DMB SY      ;
 DMB SY           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+swpa.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.zr-dsb.ld+dmb.sy
"swpa.zr; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPA W0,WZR,[X1] | DMB SY      ;
 DSB LD           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+swpa.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.zr-dsb.sy+dmb.sy
"swpa.zr; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPA W0,WZR,[X1] | DMB SY      ;
 DSB SY           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+swpa.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.zr-po+dmb.sy
"swpa.zr; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPA W0,WZR,[X1] | DMB SY      ;
 MOV W7,#1        | MOV W2,#2   ;
 STR W7,[X3]      | STR W2,[X3] ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.zr-po+dmb.sy.t
$KIT_WRAP ./LB+swpa.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpa.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpa.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpa.zr-popl+dmb.sy
"swpa.zr; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPA W0,WZR,[X1] | DMB SY      ;
 MOV W7,#1        | MOV W2,#2   ;
 STLR W7,[X3]     | STR W2,[X3] ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpa.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+swpa.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpa.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpal.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpal.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpal.zr-dmb.ld+dmb.sy
"swpal.zr; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 SWPAL W0,WZR,[X1] | DMB SY      ;
 DMB LD            | MOV W2,#2   ;
 MOV W7,#1         | STR W2,[X3] ;
 STR W7,[X3]       |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpal.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+swpal.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpal.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpal.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpal.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpal.zr-dmb.st+dmb.sy
"swpal.zr; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 SWPAL W0,WZR,[X1] | DMB SY      ;
 DMB ST            | MOV W2,#2   ;
 MOV W7,#1         | STR W2,[X3] ;
 STR W7,[X3]       |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpal.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+swpal.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpal.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpal.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpal.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpal.zr-dmb.sy+dmb.sy
"swpal.zr; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 SWPAL W0,WZR,[X1] | DMB SY      ;
 DMB SY            | MOV W2,#2   ;
 MOV W7,#1         | STR W2,[X3] ;
 STR W7,[X3]       |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpal.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+swpal.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpal.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpal.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpal.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpal.zr-dsb.ld+dmb.sy
"swpal.zr; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 SWPAL W0,WZR,[X1] | DMB SY      ;
 DSB LD            | MOV W2,#2   ;
 MOV W7,#1         | STR W2,[X3] ;
 STR W7,[X3]       |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpal.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+swpal.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpal.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpal.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpal.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpal.zr-dsb.sy+dmb.sy
"swpal.zr; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 SWPAL W0,WZR,[X1] | DMB SY      ;
 DSB SY            | MOV W2,#2   ;
 MOV W7,#1         | STR W2,[X3] ;
 STR W7,[X3]       |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpal.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+swpal.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpal.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpal.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpal.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpal.zr-po+dmb.sy
"swpal.zr; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 SWPAL W0,WZR,[X1] | DMB SY      ;
 MOV W7,#1         | MOV W2,#2   ;
 STR W7,[X3]       | STR W2,[X3] ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpal.zr-po+dmb.sy.t
$KIT_WRAP ./LB+swpal.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpal.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpal.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpal.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpal.zr-popl+dmb.sy
"swpal.zr; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0                | P1          ;
 MOV W0,#1         | LDR W0,[X1] ;
 SWPAL W0,WZR,[X1] | DMB SY      ;
 MOV W7,#1         | MOV W2,#2   ;
 STLR W7,[X3]      | STR W2,[X3] ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpal.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+swpal.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpal.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpl.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpl.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpl.zr-dmb.ld+dmb.sy
"swpl.zr; dmb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPL W0,WZR,[X1] | DMB SY      ;
 DMB LD           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpl.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./LB+swpl.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpl.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpl.zr-dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpl.zr-dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpl.zr-dmb.st+dmb.sy
"swpl.zr; dmb.st; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPL W0,WZR,[X1] | DMB SY      ;
 DMB ST           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpl.zr-dmb.st+dmb.sy.t
$KIT_WRAP ./LB+swpl.zr-dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpl.zr-dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpl.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpl.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpl.zr-dmb.sy+dmb.sy
"swpl.zr; dmb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPL W0,WZR,[X1] | DMB SY      ;
 DMB SY           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpl.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./LB+swpl.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpl.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpl.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpl.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpl.zr-dsb.ld+dmb.sy
"swpl.zr; dsb.ld; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPL W0,WZR,[X1] | DMB SY      ;
 DSB LD           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpl.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./LB+swpl.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpl.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpl.zr-dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpl.zr-dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpl.zr-dsb.sy+dmb.sy
"swpl.zr; dsb.sy; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPL W0,WZR,[X1] | DMB SY      ;
 DSB SY           | MOV W2,#2   ;
 MOV W7,#1        | STR W2,[X3] ;
 STR W7,[X3]      |             ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpl.zr-dsb.sy+dmb.sy.t
$KIT_WRAP ./LB+swpl.zr-dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpl.zr-dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpl.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpl.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpl.zr-po+dmb.sy
"swpl.zr; po; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPL W0,WZR,[X1] | DMB SY      ;
 MOV W7,#1        | MOV W2,#2   ;
 STR W7,[X3]      | STR W2,[X3] ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpl.zr-po+dmb.sy.t
$KIT_WRAP ./LB+swpl.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpl.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+swpl.zr-popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/LB+swpl.zr-popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+swpl.zr-popl+dmb.sy
"swpl.zr; popl; write || read; DMB SY; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X1] ;
 SWPL W0,WZR,[X1] | DMB SY      ;
 MOV W7,#1        | MOV W2,#2   ;
 STLR W7,[X3]     | STR W2,[X3] ;

exists ([x]=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+swpl.zr-popl+dmb.sy.t
$KIT_WRAP ./LB+swpl.zr-popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: LB+swpl.zr-popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stadd-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stadd-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stadd-dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STADD W0,[X3] ;
 DMB SY      | DMB LD        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stadd-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+amo.stadd-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stadd-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stadd-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stadd-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stadd-dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STADD W0,[X3] ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stadd-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+amo.stadd-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stadd-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stadd-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stadd-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stadd-dsb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STADD W0,[X3] ;
 DMB SY      | DSB LD        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stadd-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+amo.stadd-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stadd-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stadd-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stadd-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stadd-dsb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STADD W0,[X3] ;
 DMB SY      | DSB SY        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stadd-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+amo.stadd-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stadd-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stadd-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stadd-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stadd-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STADD W0,[X3] ;
 DMB SY      | LDR W2,[X1]   ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stadd-po.t
$KIT_WRAP ./MP+dmb.sy+amo.stadd-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stadd-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stclr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stclr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stclr-dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STCLR W0,[X3] ;
 DMB SY      | DMB LD        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stclr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+amo.stclr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stclr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stclr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stclr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stclr-dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STCLR W0,[X3] ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stclr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+amo.stclr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stclr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stclr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stclr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stclr-dsb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STCLR W0,[X3] ;
 DMB SY      | DSB LD        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stclr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+amo.stclr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stclr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stclr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stclr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stclr-dsb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STCLR W0,[X3] ;
 DMB SY      | DSB SY        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stclr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+amo.stclr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stclr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stclr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stclr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stclr-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STCLR W0,[X3] ;
 DMB SY      | LDR W2,[X1]   ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists ([y]=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stclr-po.t
$KIT_WRAP ./MP+dmb.sy+amo.stclr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stclr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.steor-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.steor-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.steor-dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STEOR W0,[X3] ;
 DMB SY      | DMB LD        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.steor-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+amo.steor-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.steor-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.steor-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.steor-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.steor-dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STEOR W0,[X3] ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.steor-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+amo.steor-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.steor-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.steor-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.steor-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.steor-dsb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STEOR W0,[X3] ;
 DMB SY      | DSB LD        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.steor-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+amo.steor-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.steor-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.steor-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.steor-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.steor-dsb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STEOR W0,[X3] ;
 DMB SY      | DSB SY        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.steor-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+amo.steor-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.steor-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.steor-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.steor-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.steor-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STEOR W0,[X3] ;
 DMB SY      | LDR W2,[X1]   ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.steor-po.t
$KIT_WRAP ./MP+dmb.sy+amo.steor-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.steor-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stset-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stset-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stset-dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STSET W0,[X3] ;
 DMB SY      | DMB LD        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stset-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+amo.stset-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stset-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stset-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stset-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stset-dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STSET W0,[X3] ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stset-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+amo.stset-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stset-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stset-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stset-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stset-dsb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STSET W0,[X3] ;
 DMB SY      | DSB LD        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stset-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+amo.stset-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stset-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stset-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stset-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stset-dsb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STSET W0,[X3] ;
 DMB SY      | DSB SY        ;
 MOV W2,#1   | LDR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stset-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+amo.stset-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stset-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+amo.stset-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+amo.stset-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+amo.stset-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STSET W0,[X3] ;
 DMB SY      | LDR W2,[X1]   ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+amo.stset-po.t
$KIT_WRAP ./MP+dmb.sy+amo.stset-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+amo.stset-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+cas.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+cas.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+cas.zr-dmb.ld
"write; DMB SY; write || cas.zr; dmb.ld; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W4,#3       ;
 STR W0,[X1]  | CAS WZR,W4,[X1] ;
 DMB SY       | DMB LD          ;
 STR WZR,[X3] | LDR W7,[X3]     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+cas.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+cas.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+cas.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+cas.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+cas.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+cas.zr-dmb.sy
"write; DMB SY; write || cas.zr; dmb.sy; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W4,#3       ;
 STR W0,[X1]  | CAS WZR,W4,[X1] ;
 DMB SY       | DMB SY          ;
 STR WZR,[X3] | LDR W7,[X3]     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+cas.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+cas.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+cas.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+cas.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+cas.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+cas.zr-dsb.ld
"write; DMB SY; write || cas.zr; dsb.ld; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W4,#3       ;
 STR W0,[X1]  | CAS WZR,W4,[X1] ;
 DMB SY       | DSB LD          ;
 STR WZR,[X3] | LDR W7,[X3]     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+cas.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+cas.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+cas.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+cas.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+cas.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+cas.zr-dsb.sy
"write; DMB SY; write || cas.zr; dsb.sy; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W4,#3       ;
 STR W0,[X1]  | CAS WZR,W4,[X1] ;
 DMB SY       | DSB SY          ;
 STR WZR,[X3] | LDR W7,[X3]     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+cas.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+cas.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+cas.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+cas.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+cas.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+cas.zr-po
"write; DMB SY; write || cas.zr; po; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W4,#3       ;
 STR W0,[X1]  | CAS WZR,W4,[X1] ;
 DMB SY       | LDR W7,[X3]     ;
 STR WZR,[X3] |                 ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+cas.zr-po.t
$KIT_WRAP ./MP+dmb.sy+cas.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+cas.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casa.reg-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casa.reg-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casa.reg-dmb.ld
"write; DMB SY; write || casa.reg; dmb.ld; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W4,#3       ;
 STR W0,[X1]  | MOV W6,#0       ;
 DMB SY       | CASA W6,W4,[X1] ;
 STR WZR,[X3] | DMB LD          ;
              | LDR W7,[X3]     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casa.reg-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+casa.reg-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casa.reg-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casa.reg-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casa.reg-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casa.reg-dmb.sy
"write; DMB SY; write || casa.reg; dmb.sy; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W4,#3       ;
 STR W0,[X1]  | MOV W6,#0       ;
 DMB SY       | CASA W6,W4,[X1] ;
 STR WZR,[X3] | DMB SY          ;
              | LDR W7,[X3]     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casa.reg-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+casa.reg-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casa.reg-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casa.reg-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casa.reg-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casa.reg-dsb.ld
"write; DMB SY; write || casa.reg; dsb.ld; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W4,#3       ;
 STR W0,[X1]  | MOV W6,#0       ;
 DMB SY       | CASA W6,W4,[X1] ;
 STR WZR,[X3] | DSB LD          ;
              | LDR W7,[X3]     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casa.reg-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+casa.reg-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casa.reg-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casa.reg-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casa.reg-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casa.reg-dsb.sy
"write; DMB SY; write || casa.reg; dsb.sy; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W4,#3       ;
 STR W0,[X1]  | MOV W6,#0       ;
 DMB SY       | CASA W6,W4,[X1] ;
 STR WZR,[X3] | DSB SY          ;
              | LDR W7,[X3]     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casa.reg-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+casa.reg-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casa.reg-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casa.reg-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casa.reg-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casa.reg-po
"write; DMB SY; write || casa.reg; po; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W4,#3       ;
 STR W0,[X1]  | MOV W6,#0       ;
 DMB SY       | CASA W6,W4,[X1] ;
 STR WZR,[X3] | LDR W7,[X3]     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casa.reg-po.t
$KIT_WRAP ./MP+dmb.sy+casa.reg-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casa.reg-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casa.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casa.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casa.zr-dmb.ld
"write; DMB SY; write || casa.zr; dmb.ld; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#1    | MOV W4,#3        ;
 STR W0,[X1]  | CASA WZR,W4,[X1] ;
 DMB SY       | DMB LD           ;
 STR WZR,[X3] | LDR W7,[X3]      ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casa.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+casa.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casa.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casa.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casa.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casa.zr-dmb.sy
"write; DMB SY; write || casa.zr; dmb.sy; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#1    | MOV W4,#3        ;
 STR W0,[X1]  | CASA WZR,W4,[X1] ;
 DMB SY       | DMB SY           ;
 STR WZR,[X3] | LDR W7,[X3]      ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casa.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+casa.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casa.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casa.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casa.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casa.zr-dsb.ld
"write; DMB SY; write || casa.zr; dsb.ld; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#1    | MOV W4,#3        ;
 STR W0,[X1]  | CASA WZR,W4,[X1] ;
 DMB SY       | DSB LD           ;
 STR WZR,[X3] | LDR W7,[X3]      ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casa.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+casa.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casa.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casa.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casa.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casa.zr-dsb.sy
"write; DMB SY; write || casa.zr; dsb.sy; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#1    | MOV W4,#3        ;
 STR W0,[X1]  | CASA WZR,W4,[X1] ;
 DMB SY       | DSB SY           ;
 STR WZR,[X3] | LDR W7,[X3]      ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casa.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+casa.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casa.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casa.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casa.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casa.zr-po
"write; DMB SY; write || casa.zr; po; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#1    | MOV W4,#3        ;
 STR W0,[X1]  | CASA WZR,W4,[X1] ;
 DMB SY       | LDR W7,[X3]      ;
 STR WZR,[X3] |                  ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casa.zr-po.t
$KIT_WRAP ./MP+dmb.sy+casa.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casa.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casal.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casal.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casal.zr-dmb.ld
"write; DMB SY; write || casal.zr; dmb.ld; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1                ;
 MOV W0,#1    | MOV W4,#3         ;
 STR W0,[X1]  | CASAL WZR,W4,[X1] ;
 DMB SY       | DMB LD            ;
 STR WZR,[X3] | LDR W7,[X3]       ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casal.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+casal.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casal.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casal.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casal.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casal.zr-dmb.sy
"write; DMB SY; write || casal.zr; dmb.sy; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1                ;
 MOV W0,#1    | MOV W4,#3         ;
 STR W0,[X1]  | CASAL WZR,W4,[X1] ;
 DMB SY       | DMB SY            ;
 STR WZR,[X3] | LDR W7,[X3]       ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casal.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+casal.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casal.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casal.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casal.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casal.zr-dsb.ld
"write; DMB SY; write || casal.zr; dsb.ld; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1                ;
 MOV W0,#1    | MOV W4,#3         ;
 STR W0,[X1]  | CASAL WZR,W4,[X1] ;
 DMB SY       | DSB LD            ;
 STR WZR,[X3] | LDR W7,[X3]       ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casal.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+casal.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casal.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casal.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casal.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casal.zr-dsb.sy
"write; DMB SY; write || casal.zr; dsb.sy; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1                ;
 MOV W0,#1    | MOV W4,#3         ;
 STR W0,[X1]  | CASAL WZR,W4,[X1] ;
 DMB SY       | DSB SY            ;
 STR WZR,[X3] | LDR W7,[X3]       ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casal.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+casal.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casal.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casal.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casal.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casal.zr-po
"write; DMB SY; write || casal.zr; po; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1                ;
 MOV W0,#1    | MOV W4,#3         ;
 STR W0,[X1]  | CASAL WZR,W4,[X1] ;
 DMB SY       | LDR W7,[X3]       ;
 STR WZR,[X3] |                   ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casal.zr-po.t
$KIT_WRAP ./MP+dmb.sy+casal.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casal.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casl.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casl.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casl.zr-dmb.ld
"write; DMB SY; write || casl.zr; dmb.ld; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#1    | MOV W4,#3        ;
 STR W0,[X1]  | CASL WZR,W4,[X1] ;
 DMB SY       | DMB LD           ;
 STR WZR,[X3] | LDR W7,[X3]      ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casl.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+casl.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casl.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casl.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casl.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casl.zr-dmb.sy
"write; DMB SY; write || casl.zr; dmb.sy; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#1    | MOV W4,#3        ;
 STR W0,[X1]  | CASL WZR,W4,[X1] ;
 DMB SY       | DMB SY           ;
 STR WZR,[X3] | LDR W7,[X3]      ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casl.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+casl.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casl.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casl.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casl.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casl.zr-dsb.ld
"write; DMB SY; write || casl.zr; dsb.ld; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#1    | MOV W4,#3        ;
 STR W0,[X1]  | CASL WZR,W4,[X1] ;
 DMB SY       | DSB LD           ;
 STR WZR,[X3] | LDR W7,[X3]      ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casl.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+casl.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casl.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casl.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casl.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casl.zr-dsb.sy
"write; DMB SY; write || casl.zr; dsb.sy; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#1    | MOV W4,#3        ;
 STR W0,[X1]  | CASL WZR,W4,[X1] ;
 DMB SY       | DSB SY           ;
 STR WZR,[X3] | LDR W7,[X3]      ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casl.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+casl.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casl.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casl.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+casl.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casl.zr-po
"write; DMB SY; write || casl.zr; po; read"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#1    | MOV W4,#3        ;
 STR W0,[X1]  | CASL WZR,W4,[X1] ;
 DMB SY       | LDR W7,[X3]      ;
 STR WZR,[X3] |                  ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+casl.zr-po.t
$KIT_WRAP ./MP+dmb.sy+casl.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casl.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadd.reg-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadd.reg-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadd.reg-dmb.ld
"write; DMB SY; write || ldadd.reg; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | LDADD W0,W5,[X1] ;
 DMB SY      | DMB LD           ;
 MOV W2,#2   | LDR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadd.reg-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldadd.reg-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadd.reg-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadd.reg-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadd.reg-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadd.reg-dmb.sy
"write; DMB SY; write || ldadd.reg; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | LDADD W0,W5,[X1] ;
 DMB SY      | DMB SY           ;
 MOV W2,#2   | LDR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadd.reg-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldadd.reg-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadd.reg-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadd.reg-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadd.reg-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadd.reg-dsb.ld
"write; DMB SY; write || ldadd.reg; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | LDADD W0,W5,[X1] ;
 DMB SY      | DSB LD           ;
 MOV W2,#2   | LDR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadd.reg-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldadd.reg-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadd.reg-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadd.reg-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadd.reg-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadd.reg-dsb.sy
"write; DMB SY; write || ldadd.reg; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | LDADD W0,W5,[X1] ;
 DMB SY      | DSB SY           ;
 MOV W2,#2   | LDR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadd.reg-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldadd.reg-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadd.reg-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadd.reg-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadd.reg-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadd.reg-po
"write; DMB SY; write || ldadd.reg; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | LDADD W0,W5,[X1] ;
 DMB SY      | LDR W7,[X3]      ;
 MOV W2,#2   |                  ;
 STR W2,[X3] |                  ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadd.reg-po.t
$KIT_WRAP ./MP+dmb.sy+ldadd.reg-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadd.reg-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadd.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadd.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadd.zr-dmb.ld
"write; DMB SY; write || ldadd.zr; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STADD W0,[X1] ;
 DMB SY      | DMB LD        ;
 MOV W2,#2   | LDR W7,[X3]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadd.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldadd.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadd.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadd.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadd.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadd.zr-dmb.sy
"write; DMB SY; write || ldadd.zr; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STADD W0,[X1] ;
 DMB SY      | DMB SY        ;
 MOV W2,#2   | LDR W7,[X3]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadd.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldadd.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadd.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadd.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadd.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadd.zr-dsb.ld
"write; DMB SY; write || ldadd.zr; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STADD W0,[X1] ;
 DMB SY      | DSB LD        ;
 MOV W2,#2   | LDR W7,[X3]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadd.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldadd.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadd.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadd.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadd.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadd.zr-dsb.sy
"write; DMB SY; write || ldadd.zr; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STADD W0,[X1] ;
 DMB SY      | DSB SY        ;
 MOV W2,#2   | LDR W7,[X3]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadd.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldadd.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadd.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadd.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadd.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadd.zr-po
"write; DMB SY; write || ldadd.zr; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STADD W0,[X1] ;
 DMB SY      | LDR W7,[X3]   ;
 MOV W2,#2   |               ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadd.zr-po.t
$KIT_WRAP ./MP+dmb.sy+ldadd.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadd.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadda.reg-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadda.reg-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadda.reg-dmb.ld
"write; DMB SY; write || ldadda.reg; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#1   | MOV W0,#1         ;
 STR W0,[X1] | LDADDA W0,W5,[X1] ;
 DMB SY      | DMB LD            ;
 MOV W2,#2   | LDR W7,[X3]       ;
 STR W2,[X3] |                   ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadda.reg-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldadda.reg-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadda.reg-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadda.reg-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadda.reg-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadda.reg-dmb.sy
"write; DMB SY; write || ldadda.reg; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#1   | MOV W0,#1         ;
 STR W0,[X1] | LDADDA W0,W5,[X1] ;
 DMB SY      | DMB SY            ;
 MOV W2,#2   | LDR W7,[X3]       ;
 STR W2,[X3] |                   ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadda.reg-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldadda.reg-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadda.reg-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadda.reg-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadda.reg-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadda.reg-dsb.ld
"write; DMB SY; write || ldadda.reg; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#1   | MOV W0,#1         ;
 STR W0,[X1] | LDADDA W0,W5,[X1] ;
 DMB SY      | DSB LD            ;
 MOV W2,#2   | LDR W7,[X3]       ;
 STR W2,[X3] |                   ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadda.reg-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldadda.reg-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadda.reg-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadda.reg-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadda.reg-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadda.reg-dsb.sy
"write; DMB SY; write || ldadda.reg; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#1   | MOV W0,#1         ;
 STR W0,[X1] | LDADDA W0,W5,[X1] ;
 DMB SY      | DSB SY            ;
 MOV W2,#2   | LDR W7,[X3]       ;
 STR W2,[X3] |                   ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadda.reg-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldadda.reg-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadda.reg-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadda.reg-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadda.reg-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadda.reg-po
"write; DMB SY; write || ldadda.reg; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#1   | MOV W0,#1         ;
 STR W0,[X1] | LDADDA W0,W5,[X1] ;
 DMB SY      | LDR W7,[X3]       ;
 MOV W2,#2   |                   ;
 STR W2,[X3] |                   ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadda.reg-po.t
$KIT_WRAP ./MP+dmb.sy+ldadda.reg-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadda.reg-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadda.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadda.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadda.zr-dmb.ld
"write; DMB SY; write || ldadda.zr; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                 ;
 MOV W0,#1   | MOV W0,#1          ;
 STR W0,[X1] | LDADDA W0,WZR,[X1] ;
 DMB SY      | DMB LD             ;
 MOV W2,#2   | LDR W7,[X3]        ;
 STR W2,[X3] |                    ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadda.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldadda.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadda.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadda.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadda.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadda.zr-dmb.sy
"write; DMB SY; write || ldadda.zr; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                 ;
 MOV W0,#1   | MOV W0,#1          ;
 STR W0,[X1] | LDADDA W0,WZR,[X1] ;
 DMB SY      | DMB SY             ;
 MOV W2,#2   | LDR W7,[X3]        ;
 STR W2,[X3] |                    ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadda.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldadda.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadda.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadda.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadda.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadda.zr-dsb.ld
"write; DMB SY; write || ldadda.zr; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                 ;
 MOV W0,#1   | MOV W0,#1          ;
 STR W0,[X1] | LDADDA W0,WZR,[X1] ;
 DMB SY      | DSB LD             ;
 MOV W2,#2   | LDR W7,[X3]        ;
 STR W2,[X3] |                    ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadda.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldadda.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadda.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadda.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadda.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadda.zr-dsb.sy
"write; DMB SY; write || ldadda.zr; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                 ;
 MOV W0,#1   | MOV W0,#1          ;
 STR W0,[X1] | LDADDA W0,WZR,[X1] ;
 DMB SY      | DSB SY             ;
 MOV W2,#2   | LDR W7,[X3]        ;
 STR W2,[X3] |                    ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadda.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldadda.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadda.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldadda.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldadda.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldadda.zr-po
"write; DMB SY; write || ldadda.zr; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                 ;
 MOV W0,#1   | MOV W0,#1          ;
 STR W0,[X1] | LDADDA W0,WZR,[X1] ;
 DMB SY      | LDR W7,[X3]        ;
 MOV W2,#2   |                    ;
 STR W2,[X3] |                    ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldadda.zr-po.t
$KIT_WRAP ./MP+dmb.sy+ldadda.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldadda.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldaddal.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldaddal.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldaddal.zr-dmb.ld
"write; DMB SY; write || ldaddal.zr; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                  ;
 MOV W0,#1   | MOV W0,#1           ;
 STR W0,[X1] | LDADDAL W0,WZR,[X1] ;
 DMB SY      | DMB LD              ;
 MOV W2,#2   | LDR W7,[X3]         ;
 STR W2,[X3] |                     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldaddal.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldaddal.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldaddal.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldaddal.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldaddal.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldaddal.zr-dmb.sy
"write; DMB SY; write || ldaddal.zr; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                  ;
 MOV W0,#1   | MOV W0,#1           ;
 STR W0,[X1] | LDADDAL W0,WZR,[X1] ;
 DMB SY      | DMB SY              ;
 MOV W2,#2   | LDR W7,[X3]         ;
 STR W2,[X3] |                     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldaddal.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldaddal.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldaddal.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldaddal.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldaddal.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldaddal.zr-dsb.ld
"write; DMB SY; write || ldaddal.zr; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                  ;
 MOV W0,#1   | MOV W0,#1           ;
 STR W0,[X1] | LDADDAL W0,WZR,[X1] ;
 DMB SY      | DSB LD              ;
 MOV W2,#2   | LDR W7,[X3]         ;
 STR W2,[X3] |                     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldaddal.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldaddal.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldaddal.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldaddal.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldaddal.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldaddal.zr-dsb.sy
"write; DMB SY; write || ldaddal.zr; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                  ;
 MOV W0,#1   | MOV W0,#1           ;
 STR W0,[X1] | LDADDAL W0,WZR,[X1] ;
 DMB SY      | DSB SY              ;
 MOV W2,#2   | LDR W7,[X3]         ;
 STR W2,[X3] |                     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldaddal.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldaddal.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldaddal.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldaddal.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldaddal.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldaddal.zr-po
"write; DMB SY; write || ldaddal.zr; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                  ;
 MOV W0,#1   | MOV W0,#1           ;
 STR W0,[X1] | LDADDAL W0,WZR,[X1] ;
 DMB SY      | LDR W7,[X3]         ;
 MOV W2,#2   |                     ;
 STR W2,[X3] |                     ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldaddal.zr-po.t
$KIT_WRAP ./MP+dmb.sy+ldaddal.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldaddal.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldaddl.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldaddl.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldaddl.zr-dmb.ld
"write; DMB SY; write || ldaddl.zr; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DMB LD         ;
 MOV W2,#2   | LDR W7,[X3]    ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldaddl.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldaddl.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldaddl.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldaddl.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldaddl.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldaddl.zr-dmb.sy
"write; DMB SY; write || ldaddl.zr; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DMB SY         ;
 MOV W2,#2   | LDR W7,[X3]    ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldaddl.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldaddl.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldaddl.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldaddl.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldaddl.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldaddl.zr-dsb.ld
"write; DMB SY; write || ldaddl.zr; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DSB LD         ;
 MOV W2,#2   | LDR W7,[X3]    ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldaddl.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldaddl.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldaddl.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldaddl.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldaddl.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldaddl.zr-dsb.sy
"write; DMB SY; write || ldaddl.zr; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DSB SY         ;
 MOV W2,#2   | LDR W7,[X3]    ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldaddl.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldaddl.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldaddl.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldaddl.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldaddl.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldaddl.zr-po
"write; DMB SY; write || ldaddl.zr; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | LDR W7,[X3]    ;
 MOV W2,#2   |                ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldaddl.zr-po.t
$KIT_WRAP ./MP+dmb.sy+ldaddl.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldaddl.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldclr.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldclr.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldclr.zr-dmb.ld
"write; DMB SY; write || ldclr.zr; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STCLR W0,[X1] ;
 DMB SY      | DMB LD        ;
 MOV W2,#3   | LDR W7,[X3]   ;
 STR W2,[X3] |               ;

exists ([y]=2 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldclr.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldclr.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldclr.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldclr.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldclr.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldclr.zr-dmb.sy
"write; DMB SY; write || ldclr.zr; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STCLR W0,[X1] ;
 DMB SY      | DMB SY        ;
 MOV W2,#3   | LDR W7,[X3]   ;
 STR W2,[X3] |               ;

exists ([y]=2 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldclr.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldclr.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldclr.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldclr.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldclr.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldclr.zr-dsb.ld
"write; DMB SY; write || ldclr.zr; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STCLR W0,[X1] ;
 DMB SY      | DSB LD        ;
 MOV W2,#3   | LDR W7,[X3]   ;
 STR W2,[X3] |               ;

exists ([y]=2 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldclr.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+ldclr.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldclr.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldclr.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldclr.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldclr.zr-dsb.sy
"write; DMB SY; write || ldclr.zr; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STCLR W0,[X1] ;
 DMB SY      | DSB SY        ;
 MOV W2,#3   | LDR W7,[X3]   ;
 STR W2,[X3] |               ;

exists ([y]=2 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldclr.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+ldclr.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldclr.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldclr.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+ldclr.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldclr.zr-po
"write; DMB SY; write || ldclr.zr; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STCLR W0,[X1] ;
 DMB SY      | LDR W7,[X3]   ;
 MOV W2,#3   |               ;
 STR W2,[X3] |               ;

exists ([y]=2 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+ldclr.zr-po.t
$KIT_WRAP ./MP+dmb.sy+ldclr.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldclr.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+staddl-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+staddl-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+staddl-dmb.ld
"write; DMB SY; write || staddl; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DMB LD         ;
 MOV W2,#2   | LDR W7,[X3]    ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+staddl-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+staddl-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+staddl-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+staddl-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+staddl-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+staddl-dmb.sy
"write; DMB SY; write || staddl; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DMB SY         ;
 MOV W2,#2   | LDR W7,[X3]    ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+staddl-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+staddl-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+staddl-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+staddl-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+staddl-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+staddl-dsb.ld
"write; DMB SY; write || staddl; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DSB LD         ;
 MOV W2,#2   | LDR W7,[X3]    ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+staddl-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+staddl-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+staddl-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+staddl-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+staddl-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+staddl-dsb.sy
"write; DMB SY; write || staddl; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DSB SY         ;
 MOV W2,#2   | LDR W7,[X3]    ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+staddl-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+staddl-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+staddl-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+staddl-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+staddl-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+staddl-po
"write; DMB SY; write || staddl; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | LDR W7,[X3]    ;
 MOV W2,#2   |                ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+staddl-po.t
$KIT_WRAP ./MP+dmb.sy+staddl-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+staddl-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swp.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swp.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swp.zr-dmb.ld
"write; DMB SY; write || swp.zr; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#1   | MOV W0,#1       ;
 STR W0,[X1] | SWP W0,WZR,[X1] ;
 DMB SY      | DMB LD          ;
 MOV W2,#2   | LDR W7,[X3]     ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swp.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+swp.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swp.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swp.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swp.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swp.zr-dmb.sy
"write; DMB SY; write || swp.zr; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#1   | MOV W0,#1       ;
 STR W0,[X1] | SWP W0,WZR,[X1] ;
 DMB SY      | DMB SY          ;
 MOV W2,#2   | LDR W7,[X3]     ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swp.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+swp.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swp.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swp.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swp.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swp.zr-dsb.ld
"write; DMB SY; write || swp.zr; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#1   | MOV W0,#1       ;
 STR W0,[X1] | SWP W0,WZR,[X1] ;
 DMB SY      | DSB LD          ;
 MOV W2,#2   | LDR W7,[X3]     ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swp.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+swp.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swp.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swp.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swp.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swp.zr-dsb.sy
"write; DMB SY; write || swp.zr; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#1   | MOV W0,#1       ;
 STR W0,[X1] | SWP W0,WZR,[X1] ;
 DMB SY      | DSB SY          ;
 MOV W2,#2   | LDR W7,[X3]     ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swp.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+swp.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swp.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swp.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swp.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swp.zr-po
"write; DMB SY; write || swp.zr; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#1   | MOV W0,#1       ;
 STR W0,[X1] | SWP W0,WZR,[X1] ;
 DMB SY      | LDR W7,[X3]     ;
 MOV W2,#2   |                 ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swp.zr-po.t
$KIT_WRAP ./MP+dmb.sy+swp.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swp.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpa.reg-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpa.reg-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpa.reg-dmb.ld
"write; DMB SY; write || swpa.reg; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#1   | MOV W0,#1       ;
 STR W0,[X1] | SWPA W0,W5,[X1] ;
 DMB SY      | DMB LD          ;
 MOV W2,#2   | LDR W7,[X3]     ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpa.reg-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+swpa.reg-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpa.reg-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpa.reg-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpa.reg-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpa.reg-dmb.sy
"write; DMB SY; write || swpa.reg; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#1   | MOV W0,#1       ;
 STR W0,[X1] | SWPA W0,W5,[X1] ;
 DMB SY      | DMB SY          ;
 MOV W2,#2   | LDR W7,[X3]     ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpa.reg-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+swpa.reg-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpa.reg-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpa.reg-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpa.reg-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpa.reg-dsb.ld
"write; DMB SY; write || swpa.reg; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#1   | MOV W0,#1       ;
 STR W0,[X1] | SWPA W0,W5,[X1] ;
 DMB SY      | DSB LD          ;
 MOV W2,#2   | LDR W7,[X3]     ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpa.reg-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+swpa.reg-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpa.reg-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpa.reg-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpa.reg-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpa.reg-dsb.sy
"write; DMB SY; write || swpa.reg; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#1   | MOV W0,#1       ;
 STR W0,[X1] | SWPA W0,W5,[X1] ;
 DMB SY      | DSB SY          ;
 MOV W2,#2   | LDR W7,[X3]     ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpa.reg-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+swpa.reg-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpa.reg-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpa.reg-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpa.reg-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpa.reg-po
"write; DMB SY; write || swpa.reg; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#1   | MOV W0,#1       ;
 STR W0,[X1] | SWPA W0,W5,[X1] ;
 DMB SY      | LDR W7,[X3]     ;
 MOV W2,#2   |                 ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpa.reg-po.t
$KIT_WRAP ./MP+dmb.sy+swpa.reg-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpa.reg-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpa.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpa.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpa.zr-dmb.ld
"write; DMB SY; write || swpa.zr; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | SWPA W0,WZR,[X1] ;
 DMB SY      | DMB LD           ;
 MOV W2,#2   | LDR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpa.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+swpa.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpa.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpa.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpa.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpa.zr-dmb.sy
"write; DMB SY; write || swpa.zr; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | SWPA W0,WZR,[X1] ;
 DMB SY      | DMB SY           ;
 MOV W2,#2   | LDR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpa.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+swpa.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpa.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpa.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpa.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpa.zr-dsb.ld
"write; DMB SY; write || swpa.zr; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | SWPA W0,WZR,[X1] ;
 DMB SY      | DSB LD           ;
 MOV W2,#2   | LDR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpa.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+swpa.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpa.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpa.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpa.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpa.zr-dsb.sy
"write; DMB SY; write || swpa.zr; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | SWPA W0,WZR,[X1] ;
 DMB SY      | DSB SY           ;
 MOV W2,#2   | LDR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpa.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+swpa.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpa.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpa.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpa.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpa.zr-po
"write; DMB SY; write || swpa.zr; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | SWPA W0,WZR,[X1] ;
 DMB SY      | LDR W7,[X3]      ;
 MOV W2,#2   |                  ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpa.zr-po.t
$KIT_WRAP ./MP+dmb.sy+swpa.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpa.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpal.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpal.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpal.zr-dmb.ld
"write; DMB SY; write || swpal.zr; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#1   | MOV W0,#1         ;
 STR W0,[X1] | SWPAL W0,WZR,[X1] ;
 DMB SY      | DMB LD            ;
 MOV W2,#2   | LDR W7,[X3]       ;
 STR W2,[X3] |                   ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpal.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+swpal.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpal.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpal.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpal.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpal.zr-dmb.sy
"write; DMB SY; write || swpal.zr; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#1   | MOV W0,#1         ;
 STR W0,[X1] | SWPAL W0,WZR,[X1] ;
 DMB SY      | DMB SY            ;
 MOV W2,#2   | LDR W7,[X3]       ;
 STR W2,[X3] |                   ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpal.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+swpal.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpal.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpal.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpal.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpal.zr-dsb.ld
"write; DMB SY; write || swpal.zr; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#1   | MOV W0,#1         ;
 STR W0,[X1] | SWPAL W0,WZR,[X1] ;
 DMB SY      | DSB LD            ;
 MOV W2,#2   | LDR W7,[X3]       ;
 STR W2,[X3] |                   ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpal.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+swpal.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpal.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpal.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpal.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpal.zr-dsb.sy
"write; DMB SY; write || swpal.zr; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#1   | MOV W0,#1         ;
 STR W0,[X1] | SWPAL W0,WZR,[X1] ;
 DMB SY      | DSB SY            ;
 MOV W2,#2   | LDR W7,[X3]       ;
 STR W2,[X3] |                   ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpal.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+swpal.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpal.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpal.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpal.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpal.zr-po
"write; DMB SY; write || swpal.zr; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#1   | MOV W0,#1         ;
 STR W0,[X1] | SWPAL W0,WZR,[X1] ;
 DMB SY      | LDR W7,[X3]       ;
 MOV W2,#2   |                   ;
 STR W2,[X3] |                   ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpal.zr-po.t
$KIT_WRAP ./MP+dmb.sy+swpal.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpal.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpl.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpl.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpl.zr-dmb.ld
"write; DMB SY; write || swpl.zr; dmb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | SWPL W0,WZR,[X1] ;
 DMB SY      | DMB LD           ;
 MOV W2,#2   | LDR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpl.zr-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+swpl.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpl.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpl.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpl.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpl.zr-dmb.sy
"write; DMB SY; write || swpl.zr; dmb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | SWPL W0,WZR,[X1] ;
 DMB SY      | DMB SY           ;
 MOV W2,#2   | LDR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpl.zr-dmb.sy.t
$KIT_WRAP ./MP+dmb.sy+swpl.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpl.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpl.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpl.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpl.zr-dsb.ld
"write; DMB SY; write || swpl.zr; dsb.ld; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | SWPL W0,WZR,[X1] ;
 DMB SY      | DSB LD           ;
 MOV W2,#2   | LDR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpl.zr-dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+swpl.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpl.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpl.zr-dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpl.zr-dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpl.zr-dsb.sy
"write; DMB SY; write || swpl.zr; dsb.sy; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | SWPL W0,WZR,[X1] ;
 DMB SY      | DSB SY           ;
 MOV W2,#2   | LDR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpl.zr-dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+swpl.zr-dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpl.zr-dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+swpl.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/MP+dmb.sy+swpl.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+swpl.zr-po
"write; DMB SY; write || swpl.zr; po; read"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | SWPL W0,WZR,[X1] ;
 DMB SY      | LDR W7,[X3]      ;
 MOV W2,#2   |                  ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+dmb.sy+swpl.zr-po.t
$KIT_WRAP ./MP+dmb.sy+swpl.zr-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+swpl.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.sy-amo.stadd-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.stadd-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.sy-amo.stadd-dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X2=z; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STR W0,[X3]   ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W4,#1     ;
 STR W2,[X3] | STADD W4,[X2] ;
             | DMB LD        ;
             | LDR W5,[X1]   ;

exists ([y]=2 /\ 1:X5=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.sy-amo.stadd-dmb.ld.t
$KIT_WRAP ./R+dmb.sy+dmb.sy-amo.stadd-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.sy-amo.stadd-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.sy-amo.stadd-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.stadd-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.sy-amo.stadd-dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X2=z; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STR W0,[X3]   ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W4,#1     ;
 STR W2,[X3] | STADD W4,[X2] ;
             | DMB SY        ;
             | LDR W5,[X1]   ;

exists ([y]=2 /\ 1:X5=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.sy-amo.stadd-dmb.sy.t
$KIT_WRAP ./R+dmb.sy+dmb.sy-amo.stadd-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.sy-amo.stadd-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.sy-amo.stclr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.stclr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.sy-amo.stclr-dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X2=z; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STR W0,[X3]   ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W4,#1     ;
 STR W2,[X3] | STCLR W4,[X2] ;
             | DMB LD        ;
             | LDR W5,[X1]   ;

exists ([y]=2 /\ 1:X5=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.sy-amo.stclr-dmb.ld.t
$KIT_WRAP ./R+dmb.sy+dmb.sy-amo.stclr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.sy-amo.stclr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.sy-amo.stclr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.stclr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.sy-amo.stclr-dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X2=z; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STR W0,[X3]   ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W4,#1     ;
 STR W2,[X3] | STCLR W4,[X2] ;
             | DMB SY        ;
             | LDR W5,[X1]   ;

exists ([y]=2 /\ 1:X5=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.sy-amo.stclr-dmb.sy.t
$KIT_WRAP ./R+dmb.sy+dmb.sy-amo.stclr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.sy-amo.stclr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.sy-amo.steor-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.steor-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.sy-amo.steor-dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X2=z; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STR W0,[X3]   ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W4,#1     ;
 STR W2,[X3] | STEOR W4,[X2] ;
             | DMB LD        ;
             | LDR W5,[X1]   ;

exists ([y]=2 /\ 1:X5=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.sy-amo.steor-dmb.ld.t
$KIT_WRAP ./R+dmb.sy+dmb.sy-amo.steor-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.sy-amo.steor-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.sy-amo.steor-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.steor-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.sy-amo.steor-dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X2=z; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STR W0,[X3]   ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W4,#1     ;
 STR W2,[X3] | STEOR W4,[X2] ;
             | DMB SY        ;
             | LDR W5,[X1]   ;

exists ([y]=2 /\ 1:X5=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.sy-amo.steor-dmb.sy.t
$KIT_WRAP ./R+dmb.sy+dmb.sy-amo.steor-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.sy-amo.steor-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.sy-amo.stset-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.stset-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.sy-amo.stset-dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X2=z; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STR W0,[X3]   ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W4,#1     ;
 STR W2,[X3] | STSET W4,[X2] ;
             | DMB LD        ;
             | LDR W5,[X1]   ;

exists ([y]=2 /\ 1:X5=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.sy-amo.stset-dmb.ld.t
$KIT_WRAP ./R+dmb.sy+dmb.sy-amo.stset-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.sy-amo.stset-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.sy-amo.stset-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.stset-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.sy-amo.stset-dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X2=z; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STR W0,[X3]   ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W4,#1     ;
 STR W2,[X3] | STSET W4,[X2] ;
             | DMB SY        ;
             | LDR W5,[X1]   ;

exists ([y]=2 /\ 1:X5=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.sy-amo.stset-dmb.sy.t
$KIT_WRAP ./R+dmb.sy+dmb.sy-amo.stset-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.sy-amo.stset-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.stadd-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.stadd-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.stadd-dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STADD W0,[X3] ;
 DMB SY      | DMB LD        ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X1]   ;

exists ([x]=2 /\ [y]=3)
Generated assembler
EOF
cat S+dmb.sy+amo.stadd-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+amo.stadd-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.stadd-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.stadd-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.stadd-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.stadd-dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STADD W0,[X3] ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X1]   ;

exists ([x]=2 /\ [y]=3)
Generated assembler
EOF
cat S+dmb.sy+amo.stadd-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+amo.stadd-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.stadd-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.stadd-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.stadd-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.stadd-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STADD W0,[X3] ;
 DMB SY      | MOV W2,#1     ;
 MOV W2,#1   | STR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([x]=2 /\ [y]=3)
Generated assembler
EOF
cat S+dmb.sy+amo.stadd-po.t
$KIT_WRAP ./S+dmb.sy+amo.stadd-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.stadd-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.stadd-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.stadd-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.stadd-popl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STADD W0,[X3] ;
 DMB SY      | MOV W2,#1     ;
 MOV W2,#1   | STLR W2,[X1]  ;
 STR W2,[X3] |               ;

exists ([x]=2 /\ [y]=3)
Generated assembler
EOF
cat S+dmb.sy+amo.stadd-popl.t
$KIT_WRAP ./S+dmb.sy+amo.stadd-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.stadd-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.stclr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.stclr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.stclr-dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STCLR W0,[X3] ;
 DMB SY      | DMB LD        ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X1]   ;

exists ([x]=2 /\ [y]=1)
Generated assembler
EOF
cat S+dmb.sy+amo.stclr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+amo.stclr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.stclr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.stclr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.stclr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.stclr-dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STCLR W0,[X3] ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X1]   ;

exists ([x]=2 /\ [y]=1)
Generated assembler
EOF
cat S+dmb.sy+amo.stclr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+amo.stclr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.stclr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.stclr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.stclr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.stclr-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STCLR W0,[X3] ;
 DMB SY      | MOV W2,#1     ;
 MOV W2,#1   | STR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([x]=2 /\ [y]=1)
Generated assembler
EOF
cat S+dmb.sy+amo.stclr-po.t
$KIT_WRAP ./S+dmb.sy+amo.stclr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.stclr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.stclr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.stclr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.stclr-popl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STCLR W0,[X3] ;
 DMB SY      | MOV W2,#1     ;
 MOV W2,#1   | STLR W2,[X1]  ;
 STR W2,[X3] |               ;

exists ([x]=2 /\ [y]=1)
Generated assembler
EOF
cat S+dmb.sy+amo.stclr-popl.t
$KIT_WRAP ./S+dmb.sy+amo.stclr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.stclr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.steor-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.steor-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.steor-dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STEOR W0,[X3] ;
 DMB SY      | DMB LD        ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X1]   ;

exists ([x]=2 /\ [y]=3)
Generated assembler
EOF
cat S+dmb.sy+amo.steor-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+amo.steor-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.steor-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.steor-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.steor-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.steor-dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STEOR W0,[X3] ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X1]   ;

exists ([x]=2 /\ [y]=3)
Generated assembler
EOF
cat S+dmb.sy+amo.steor-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+amo.steor-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.steor-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.steor-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.steor-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.steor-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STEOR W0,[X3] ;
 DMB SY      | MOV W2,#1     ;
 MOV W2,#1   | STR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([x]=2 /\ [y]=3)
Generated assembler
EOF
cat S+dmb.sy+amo.steor-po.t
$KIT_WRAP ./S+dmb.sy+amo.steor-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.steor-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.steor-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.steor-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.steor-popl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STEOR W0,[X3] ;
 DMB SY      | MOV W2,#1     ;
 MOV W2,#1   | STLR W2,[X1]  ;
 STR W2,[X3] |               ;

exists ([x]=2 /\ [y]=3)
Generated assembler
EOF
cat S+dmb.sy+amo.steor-popl.t
$KIT_WRAP ./S+dmb.sy+amo.steor-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.steor-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.stset-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.stset-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.stset-dmb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STSET W0,[X3] ;
 DMB SY      | DMB LD        ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X1]   ;

exists ([x]=2 /\ [y]=3)
Generated assembler
EOF
cat S+dmb.sy+amo.stset-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+amo.stset-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.stset-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.stset-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.stset-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.stset-dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STSET W0,[X3] ;
 DMB SY      | DMB SY        ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X1]   ;

exists ([x]=2 /\ [y]=3)
Generated assembler
EOF
cat S+dmb.sy+amo.stset-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+amo.stset-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.stset-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.stset-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.stset-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.stset-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STSET W0,[X3] ;
 DMB SY      | MOV W2,#1     ;
 MOV W2,#1   | STR W2,[X1]   ;
 STR W2,[X3] |               ;

exists ([x]=2 /\ [y]=3)
Generated assembler
EOF
cat S+dmb.sy+amo.stset-po.t
$KIT_WRAP ./S+dmb.sy+amo.stset-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.stset-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+amo.stset-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+amo.stset-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+amo.stset-popl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#2     ;
 STR W0,[X1] | STSET W0,[X3] ;
 DMB SY      | MOV W2,#1     ;
 MOV W2,#1   | STLR W2,[X1]  ;
 STR W2,[X3] |               ;

exists ([x]=2 /\ [y]=3)
Generated assembler
EOF
cat S+dmb.sy+amo.stset-popl.t
$KIT_WRAP ./S+dmb.sy+amo.stset-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+amo.stset-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+cas.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+cas.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+cas.zr-dmb.ld
"write; DMB SY; write || cas.zr; dmb.ld; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#2    | MOV W4,#3       ;
 STR W0,[X1]  | CAS WZR,W4,[X1] ;
 DMB SY       | DMB LD          ;
 STR WZR,[X3] | MOV W7,#1       ;
              | STR W7,[X3]     ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+cas.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+cas.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+cas.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+cas.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+cas.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+cas.zr-dmb.sy
"write; DMB SY; write || cas.zr; dmb.sy; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#2    | MOV W4,#3       ;
 STR W0,[X1]  | CAS WZR,W4,[X1] ;
 DMB SY       | DMB SY          ;
 STR WZR,[X3] | MOV W7,#1       ;
              | STR W7,[X3]     ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+cas.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+cas.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+cas.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+cas.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+cas.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+cas.zr-dsb.ld
"write; DMB SY; write || cas.zr; dsb.ld; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#2    | MOV W4,#3       ;
 STR W0,[X1]  | CAS WZR,W4,[X1] ;
 DMB SY       | DSB LD          ;
 STR WZR,[X3] | MOV W7,#1       ;
              | STR W7,[X3]     ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+cas.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+cas.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+cas.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+cas.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+cas.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+cas.zr-po
"write; DMB SY; write || cas.zr; po; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#2    | MOV W4,#3       ;
 STR W0,[X1]  | CAS WZR,W4,[X1] ;
 DMB SY       | MOV W7,#1       ;
 STR WZR,[X3] | STR W7,[X3]     ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+cas.zr-po.t
$KIT_WRAP ./S+dmb.sy+cas.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+cas.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+cas.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+cas.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+cas.zr-popl
"write; DMB SY; write || cas.zr; popl; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#2    | MOV W4,#3       ;
 STR W0,[X1]  | CAS WZR,W4,[X1] ;
 DMB SY       | MOV W7,#1       ;
 STR WZR,[X3] | STLR W7,[X3]    ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+cas.zr-popl.t
$KIT_WRAP ./S+dmb.sy+cas.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+cas.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casa.reg-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casa.reg-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casa.reg-dmb.ld
"write; DMB SY; write || casa.reg; dmb.ld; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#2    | MOV W4,#3       ;
 STR W0,[X1]  | MOV W6,#0       ;
 DMB SY       | CASA W6,W4,[X1] ;
 STR WZR,[X3] | DMB LD          ;
              | MOV W7,#1       ;
              | STR W7,[X3]     ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casa.reg-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+casa.reg-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casa.reg-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casa.reg-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casa.reg-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casa.reg-dmb.sy
"write; DMB SY; write || casa.reg; dmb.sy; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#2    | MOV W4,#3       ;
 STR W0,[X1]  | MOV W6,#0       ;
 DMB SY       | CASA W6,W4,[X1] ;
 STR WZR,[X3] | DMB SY          ;
              | MOV W7,#1       ;
              | STR W7,[X3]     ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casa.reg-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+casa.reg-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casa.reg-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casa.reg-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casa.reg-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casa.reg-dsb.ld
"write; DMB SY; write || casa.reg; dsb.ld; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#2    | MOV W4,#3       ;
 STR W0,[X1]  | MOV W6,#0       ;
 DMB SY       | CASA W6,W4,[X1] ;
 STR WZR,[X3] | DSB LD          ;
              | MOV W7,#1       ;
              | STR W7,[X3]     ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casa.reg-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+casa.reg-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casa.reg-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casa.reg-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casa.reg-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casa.reg-po
"write; DMB SY; write || casa.reg; po; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#2    | MOV W4,#3       ;
 STR W0,[X1]  | MOV W6,#0       ;
 DMB SY       | CASA W6,W4,[X1] ;
 STR WZR,[X3] | MOV W7,#1       ;
              | STR W7,[X3]     ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casa.reg-po.t
$KIT_WRAP ./S+dmb.sy+casa.reg-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casa.reg-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casa.reg-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casa.reg-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casa.reg-popl
"write; DMB SY; write || casa.reg; popl; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1              ;
 MOV W0,#2    | MOV W4,#3       ;
 STR W0,[X1]  | MOV W6,#0       ;
 DMB SY       | CASA W6,W4,[X1] ;
 STR WZR,[X3] | MOV W7,#1       ;
              | STLR W7,[X3]    ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casa.reg-popl.t
$KIT_WRAP ./S+dmb.sy+casa.reg-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casa.reg-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casa.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casa.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casa.zr-dmb.ld
"write; DMB SY; write || casa.zr; dmb.ld; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#2    | MOV W4,#3        ;
 STR W0,[X1]  | CASA WZR,W4,[X1] ;
 DMB SY       | DMB LD           ;
 STR WZR,[X3] | MOV W7,#1        ;
              | STR W7,[X3]      ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casa.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+casa.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casa.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casa.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casa.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casa.zr-dmb.sy
"write; DMB SY; write || casa.zr; dmb.sy; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#2    | MOV W4,#3        ;
 STR W0,[X1]  | CASA WZR,W4,[X1] ;
 DMB SY       | DMB SY           ;
 STR WZR,[X3] | MOV W7,#1        ;
              | STR W7,[X3]      ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casa.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+casa.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casa.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casa.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casa.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casa.zr-dsb.ld
"write; DMB SY; write || casa.zr; dsb.ld; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#2    | MOV W4,#3        ;
 STR W0,[X1]  | CASA WZR,W4,[X1] ;
 DMB SY       | DSB LD           ;
 STR WZR,[X3] | MOV W7,#1        ;
              | STR W7,[X3]      ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casa.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+casa.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casa.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casa.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casa.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casa.zr-po
"write; DMB SY; write || casa.zr; po; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#2    | MOV W4,#3        ;
 STR W0,[X1]  | CASA WZR,W4,[X1] ;
 DMB SY       | MOV W7,#1        ;
 STR WZR,[X3] | STR W7,[X3]      ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casa.zr-po.t
$KIT_WRAP ./S+dmb.sy+casa.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casa.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casa.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casa.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casa.zr-popl
"write; DMB SY; write || casa.zr; popl; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#2    | MOV W4,#3        ;
 STR W0,[X1]  | CASA WZR,W4,[X1] ;
 DMB SY       | MOV W7,#1        ;
 STR WZR,[X3] | STLR W7,[X3]     ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casa.zr-popl.t
$KIT_WRAP ./S+dmb.sy+casa.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casa.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casal.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casal.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casal.zr-dmb.ld
"write; DMB SY; write || casal.zr; dmb.ld; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1                ;
 MOV W0,#2    | MOV W4,#3         ;
 STR W0,[X1]  | CASAL WZR,W4,[X1] ;
 DMB SY       | DMB LD            ;
 STR WZR,[X3] | MOV W7,#1         ;
              | STR W7,[X3]       ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casal.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+casal.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casal.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casal.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casal.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casal.zr-dmb.sy
"write; DMB SY; write || casal.zr; dmb.sy; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1                ;
 MOV W0,#2    | MOV W4,#3         ;
 STR W0,[X1]  | CASAL WZR,W4,[X1] ;
 DMB SY       | DMB SY            ;
 STR WZR,[X3] | MOV W7,#1         ;
              | STR W7,[X3]       ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casal.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+casal.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casal.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casal.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casal.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casal.zr-dsb.ld
"write; DMB SY; write || casal.zr; dsb.ld; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1                ;
 MOV W0,#2    | MOV W4,#3         ;
 STR W0,[X1]  | CASAL WZR,W4,[X1] ;
 DMB SY       | DSB LD            ;
 STR WZR,[X3] | MOV W7,#1         ;
              | STR W7,[X3]       ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casal.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+casal.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casal.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casal.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casal.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casal.zr-po
"write; DMB SY; write || casal.zr; po; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1                ;
 MOV W0,#2    | MOV W4,#3         ;
 STR W0,[X1]  | CASAL WZR,W4,[X1] ;
 DMB SY       | MOV W7,#1         ;
 STR WZR,[X3] | STR W7,[X3]       ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casal.zr-po.t
$KIT_WRAP ./S+dmb.sy+casal.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casal.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casal.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casal.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casal.zr-popl
"write; DMB SY; write || casal.zr; popl; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1                ;
 MOV W0,#2    | MOV W4,#3         ;
 STR W0,[X1]  | CASAL WZR,W4,[X1] ;
 DMB SY       | MOV W7,#1         ;
 STR WZR,[X3] | STLR W7,[X3]      ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casal.zr-popl.t
$KIT_WRAP ./S+dmb.sy+casal.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casal.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casl.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casl.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casl.zr-dmb.ld
"write; DMB SY; write || casl.zr; dmb.ld; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#2    | MOV W4,#3        ;
 STR W0,[X1]  | CASL WZR,W4,[X1] ;
 DMB SY       | DMB LD           ;
 STR WZR,[X3] | MOV W7,#1        ;
              | STR W7,[X3]      ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casl.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+casl.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casl.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casl.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casl.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casl.zr-dmb.sy
"write; DMB SY; write || casl.zr; dmb.sy; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#2    | MOV W4,#3        ;
 STR W0,[X1]  | CASL WZR,W4,[X1] ;
 DMB SY       | DMB SY           ;
 STR WZR,[X3] | MOV W7,#1        ;
              | STR W7,[X3]      ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casl.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+casl.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casl.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casl.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casl.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casl.zr-dsb.ld
"write; DMB SY; write || casl.zr; dsb.ld; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#2    | MOV W4,#3        ;
 STR W0,[X1]  | CASL WZR,W4,[X1] ;
 DMB SY       | DSB LD           ;
 STR WZR,[X3] | MOV W7,#1        ;
              | STR W7,[X3]      ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casl.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+casl.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casl.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casl.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casl.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casl.zr-po
"write; DMB SY; write || casl.zr; po; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#2    | MOV W4,#3        ;
 STR W0,[X1]  | CASL WZR,W4,[X1] ;
 DMB SY       | MOV W7,#1        ;
 STR WZR,[X3] | STR W7,[X3]      ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casl.zr-po.t
$KIT_WRAP ./S+dmb.sy+casl.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casl.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+casl.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+casl.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+casl.zr-popl
"write; DMB SY; write || casl.zr; popl; write"

{
 [y]=5;
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0           | P1               ;
 MOV W0,#2    | MOV W4,#3        ;
 STR W0,[X1]  | CASL WZR,W4,[X1] ;
 DMB SY       | MOV W7,#1        ;
 STR WZR,[X3] | STLR W7,[X3]     ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+casl.zr-popl.t
$KIT_WRAP ./S+dmb.sy+casl.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+casl.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadd.reg-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadd.reg-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadd.reg-dmb.ld
"write; DMB SY; write || ldadd.reg; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | LDADD W0,W5,[X1] ;
 DMB SY      | DMB LD           ;
 MOV W2,#2   | MOV W7,#1        ;
 STR W2,[X3] | STR W7,[X3]      ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadd.reg-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+ldadd.reg-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadd.reg-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadd.reg-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadd.reg-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadd.reg-dmb.sy
"write; DMB SY; write || ldadd.reg; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | LDADD W0,W5,[X1] ;
 DMB SY      | DMB SY           ;
 MOV W2,#2   | MOV W7,#1        ;
 STR W2,[X3] | STR W7,[X3]      ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadd.reg-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+ldadd.reg-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadd.reg-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadd.reg-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadd.reg-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadd.reg-dsb.ld
"write; DMB SY; write || ldadd.reg; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | LDADD W0,W5,[X1] ;
 DMB SY      | DSB LD           ;
 MOV W2,#2   | MOV W7,#1        ;
 STR W2,[X3] | STR W7,[X3]      ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadd.reg-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+ldadd.reg-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadd.reg-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadd.reg-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadd.reg-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadd.reg-po
"write; DMB SY; write || ldadd.reg; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | LDADD W0,W5,[X1] ;
 DMB SY      | MOV W7,#1        ;
 MOV W2,#2   | STR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadd.reg-po.t
$KIT_WRAP ./S+dmb.sy+ldadd.reg-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadd.reg-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadd.reg-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadd.reg-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadd.reg-popl
"write; DMB SY; write || ldadd.reg; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | LDADD W0,W5,[X1] ;
 DMB SY      | MOV W7,#1        ;
 MOV W2,#2   | STLR W7,[X3]     ;
 STR W2,[X3] |                  ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadd.reg-popl.t
$KIT_WRAP ./S+dmb.sy+ldadd.reg-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadd.reg-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadd.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadd.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadd.zr-dmb.ld
"write; DMB SY; write || ldadd.zr; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#1     ;
 STR W0,[X1] | STADD W0,[X1] ;
 DMB SY      | DMB LD        ;
 MOV W2,#2   | MOV W7,#1     ;
 STR W2,[X3] | STR W7,[X3]   ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadd.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+ldadd.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadd.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadd.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadd.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadd.zr-dmb.sy
"write; DMB SY; write || ldadd.zr; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#1     ;
 STR W0,[X1] | STADD W0,[X1] ;
 DMB SY      | DMB SY        ;
 MOV W2,#2   | MOV W7,#1     ;
 STR W2,[X3] | STR W7,[X3]   ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadd.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+ldadd.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadd.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadd.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadd.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadd.zr-dsb.ld
"write; DMB SY; write || ldadd.zr; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#1     ;
 STR W0,[X1] | STADD W0,[X1] ;
 DMB SY      | DSB LD        ;
 MOV W2,#2   | MOV W7,#1     ;
 STR W2,[X3] | STR W7,[X3]   ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadd.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+ldadd.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadd.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadd.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadd.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadd.zr-po
"write; DMB SY; write || ldadd.zr; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#1     ;
 STR W0,[X1] | STADD W0,[X1] ;
 DMB SY      | MOV W7,#1     ;
 MOV W2,#2   | STR W7,[X3]   ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadd.zr-po.t
$KIT_WRAP ./S+dmb.sy+ldadd.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadd.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadd.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadd.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadd.zr-popl
"write; DMB SY; write || ldadd.zr; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#1     ;
 STR W0,[X1] | STADD W0,[X1] ;
 DMB SY      | MOV W7,#1     ;
 MOV W2,#2   | STLR W7,[X3]  ;
 STR W2,[X3] |               ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadd.zr-popl.t
$KIT_WRAP ./S+dmb.sy+ldadd.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadd.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadda.reg-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadda.reg-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadda.reg-dmb.ld
"write; DMB SY; write || ldadda.reg; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#2   | MOV W0,#1         ;
 STR W0,[X1] | LDADDA W0,W5,[X1] ;
 DMB SY      | DMB LD            ;
 MOV W2,#2   | MOV W7,#1         ;
 STR W2,[X3] | STR W7,[X3]       ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadda.reg-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+ldadda.reg-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadda.reg-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadda.reg-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadda.reg-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadda.reg-dmb.sy
"write; DMB SY; write || ldadda.reg; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#2   | MOV W0,#1         ;
 STR W0,[X1] | LDADDA W0,W5,[X1] ;
 DMB SY      | DMB SY            ;
 MOV W2,#2   | MOV W7,#1         ;
 STR W2,[X3] | STR W7,[X3]       ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadda.reg-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+ldadda.reg-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadda.reg-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadda.reg-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadda.reg-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadda.reg-dsb.ld
"write; DMB SY; write || ldadda.reg; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#2   | MOV W0,#1         ;
 STR W0,[X1] | LDADDA W0,W5,[X1] ;
 DMB SY      | DSB LD            ;
 MOV W2,#2   | MOV W7,#1         ;
 STR W2,[X3] | STR W7,[X3]       ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadda.reg-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+ldadda.reg-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadda.reg-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadda.reg-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadda.reg-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadda.reg-po
"write; DMB SY; write || ldadda.reg; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#2   | MOV W0,#1         ;
 STR W0,[X1] | LDADDA W0,W5,[X1] ;
 DMB SY      | MOV W7,#1         ;
 MOV W2,#2   | STR W7,[X3]       ;
 STR W2,[X3] |                   ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadda.reg-po.t
$KIT_WRAP ./S+dmb.sy+ldadda.reg-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadda.reg-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadda.reg-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadda.reg-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadda.reg-popl
"write; DMB SY; write || ldadda.reg; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#2   | MOV W0,#1         ;
 STR W0,[X1] | LDADDA W0,W5,[X1] ;
 DMB SY      | MOV W7,#1         ;
 MOV W2,#2   | STLR W7,[X3]      ;
 STR W2,[X3] |                   ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadda.reg-popl.t
$KIT_WRAP ./S+dmb.sy+ldadda.reg-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadda.reg-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadda.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadda.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadda.zr-dmb.ld
"write; DMB SY; write || ldadda.zr; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                 ;
 MOV W0,#2   | MOV W0,#1          ;
 STR W0,[X1] | LDADDA W0,WZR,[X1] ;
 DMB SY      | DMB LD             ;
 MOV W2,#2   | MOV W7,#1          ;
 STR W2,[X3] | STR W7,[X3]        ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadda.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+ldadda.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadda.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadda.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadda.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadda.zr-dmb.sy
"write; DMB SY; write || ldadda.zr; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                 ;
 MOV W0,#2   | MOV W0,#1          ;
 STR W0,[X1] | LDADDA W0,WZR,[X1] ;
 DMB SY      | DMB SY             ;
 MOV W2,#2   | MOV W7,#1          ;
 STR W2,[X3] | STR W7,[X3]        ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadda.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+ldadda.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadda.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadda.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadda.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadda.zr-dsb.ld
"write; DMB SY; write || ldadda.zr; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                 ;
 MOV W0,#2   | MOV W0,#1          ;
 STR W0,[X1] | LDADDA W0,WZR,[X1] ;
 DMB SY      | DSB LD             ;
 MOV W2,#2   | MOV W7,#1          ;
 STR W2,[X3] | STR W7,[X3]        ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadda.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+ldadda.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadda.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadda.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadda.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadda.zr-po
"write; DMB SY; write || ldadda.zr; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                 ;
 MOV W0,#2   | MOV W0,#1          ;
 STR W0,[X1] | LDADDA W0,WZR,[X1] ;
 DMB SY      | MOV W7,#1          ;
 MOV W2,#2   | STR W7,[X3]        ;
 STR W2,[X3] |                    ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadda.zr-po.t
$KIT_WRAP ./S+dmb.sy+ldadda.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadda.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldadda.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldadda.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldadda.zr-popl
"write; DMB SY; write || ldadda.zr; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                 ;
 MOV W0,#2   | MOV W0,#1          ;
 STR W0,[X1] | LDADDA W0,WZR,[X1] ;
 DMB SY      | MOV W7,#1          ;
 MOV W2,#2   | STLR W7,[X3]       ;
 STR W2,[X3] |                    ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldadda.zr-popl.t
$KIT_WRAP ./S+dmb.sy+ldadda.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldadda.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldaddal.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldaddal.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldaddal.zr-dmb.ld
"write; DMB SY; write || ldaddal.zr; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                  ;
 MOV W0,#2   | MOV W0,#1           ;
 STR W0,[X1] | LDADDAL W0,WZR,[X1] ;
 DMB SY      | DMB LD              ;
 MOV W2,#2   | MOV W7,#1           ;
 STR W2,[X3] | STR W7,[X3]         ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldaddal.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+ldaddal.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldaddal.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldaddal.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldaddal.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldaddal.zr-dmb.sy
"write; DMB SY; write || ldaddal.zr; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                  ;
 MOV W0,#2   | MOV W0,#1           ;
 STR W0,[X1] | LDADDAL W0,WZR,[X1] ;
 DMB SY      | DMB SY              ;
 MOV W2,#2   | MOV W7,#1           ;
 STR W2,[X3] | STR W7,[X3]         ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldaddal.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+ldaddal.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldaddal.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldaddal.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldaddal.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldaddal.zr-dsb.ld
"write; DMB SY; write || ldaddal.zr; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                  ;
 MOV W0,#2   | MOV W0,#1           ;
 STR W0,[X1] | LDADDAL W0,WZR,[X1] ;
 DMB SY      | DSB LD              ;
 MOV W2,#2   | MOV W7,#1           ;
 STR W2,[X3] | STR W7,[X3]         ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldaddal.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+ldaddal.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldaddal.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldaddal.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldaddal.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldaddal.zr-po
"write; DMB SY; write || ldaddal.zr; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                  ;
 MOV W0,#2   | MOV W0,#1           ;
 STR W0,[X1] | LDADDAL W0,WZR,[X1] ;
 DMB SY      | MOV W7,#1           ;
 MOV W2,#2   | STR W7,[X3]         ;
 STR W2,[X3] |                     ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldaddal.zr-po.t
$KIT_WRAP ./S+dmb.sy+ldaddal.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldaddal.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldaddal.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldaddal.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldaddal.zr-popl
"write; DMB SY; write || ldaddal.zr; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                  ;
 MOV W0,#2   | MOV W0,#1           ;
 STR W0,[X1] | LDADDAL W0,WZR,[X1] ;
 DMB SY      | MOV W7,#1           ;
 MOV W2,#2   | STLR W7,[X3]        ;
 STR W2,[X3] |                     ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldaddal.zr-popl.t
$KIT_WRAP ./S+dmb.sy+ldaddal.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldaddal.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldaddl.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldaddl.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldaddl.zr-dmb.ld
"write; DMB SY; write || ldaddl.zr; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#2   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DMB LD         ;
 MOV W2,#2   | MOV W7,#1      ;
 STR W2,[X3] | STR W7,[X3]    ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldaddl.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+ldaddl.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldaddl.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldaddl.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldaddl.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldaddl.zr-dmb.sy
"write; DMB SY; write || ldaddl.zr; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#2   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DMB SY         ;
 MOV W2,#2   | MOV W7,#1      ;
 STR W2,[X3] | STR W7,[X3]    ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldaddl.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+ldaddl.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldaddl.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldaddl.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldaddl.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldaddl.zr-dsb.ld
"write; DMB SY; write || ldaddl.zr; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#2   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DSB LD         ;
 MOV W2,#2   | MOV W7,#1      ;
 STR W2,[X3] | STR W7,[X3]    ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldaddl.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+ldaddl.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldaddl.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldaddl.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldaddl.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldaddl.zr-po
"write; DMB SY; write || ldaddl.zr; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#2   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | MOV W7,#1      ;
 MOV W2,#2   | STR W7,[X3]    ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldaddl.zr-po.t
$KIT_WRAP ./S+dmb.sy+ldaddl.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldaddl.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldaddl.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldaddl.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldaddl.zr-popl
"write; DMB SY; write || ldaddl.zr; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#2   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | MOV W7,#1      ;
 MOV W2,#2   | STLR W7,[X3]   ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldaddl.zr-popl.t
$KIT_WRAP ./S+dmb.sy+ldaddl.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldaddl.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldclr.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldclr.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldclr.zr-dmb.ld
"write; DMB SY; write || ldclr.zr; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#1     ;
 STR W0,[X1] | STCLR W0,[X1] ;
 DMB SY      | DMB LD        ;
 MOV W2,#3   | MOV W7,#1     ;
 STR W2,[X3] | STR W7,[X3]   ;

exists ([y]=2 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldclr.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+ldclr.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldclr.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldclr.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldclr.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldclr.zr-dmb.sy
"write; DMB SY; write || ldclr.zr; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#1     ;
 STR W0,[X1] | STCLR W0,[X1] ;
 DMB SY      | DMB SY        ;
 MOV W2,#3   | MOV W7,#1     ;
 STR W2,[X3] | STR W7,[X3]   ;

exists ([y]=2 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldclr.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+ldclr.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldclr.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldclr.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldclr.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldclr.zr-dsb.ld
"write; DMB SY; write || ldclr.zr; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#1     ;
 STR W0,[X1] | STCLR W0,[X1] ;
 DMB SY      | DSB LD        ;
 MOV W2,#3   | MOV W7,#1     ;
 STR W2,[X3] | STR W7,[X3]   ;

exists ([y]=2 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldclr.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+ldclr.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldclr.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldclr.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldclr.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldclr.zr-po
"write; DMB SY; write || ldclr.zr; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#1     ;
 STR W0,[X1] | STCLR W0,[X1] ;
 DMB SY      | MOV W7,#1     ;
 MOV W2,#3   | STR W7,[X3]   ;
 STR W2,[X3] |               ;

exists ([y]=2 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldclr.zr-po.t
$KIT_WRAP ./S+dmb.sy+ldclr.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldclr.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+ldclr.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+ldclr.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+ldclr.zr-popl
"write; DMB SY; write || ldclr.zr; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1            ;
 MOV W0,#2   | MOV W0,#1     ;
 STR W0,[X1] | STCLR W0,[X1] ;
 DMB SY      | MOV W7,#1     ;
 MOV W2,#3   | STLR W7,[X3]  ;
 STR W2,[X3] |               ;

exists ([y]=2 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+ldclr.zr-popl.t
$KIT_WRAP ./S+dmb.sy+ldclr.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+ldclr.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+staddl-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+staddl-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+staddl-dmb.ld
"write; DMB SY; write || staddl; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#2   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DMB LD         ;
 MOV W2,#2   | MOV W7,#1      ;
 STR W2,[X3] | STR W7,[X3]    ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+staddl-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+staddl-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+staddl-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+staddl-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+staddl-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+staddl-dmb.sy
"write; DMB SY; write || staddl; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#2   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DMB SY         ;
 MOV W2,#2   | MOV W7,#1      ;
 STR W2,[X3] | STR W7,[X3]    ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+staddl-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+staddl-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+staddl-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+staddl-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+staddl-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+staddl-dsb.ld
"write; DMB SY; write || staddl; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#2   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | DSB LD         ;
 MOV W2,#2   | MOV W7,#1      ;
 STR W2,[X3] | STR W7,[X3]    ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+staddl-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+staddl-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+staddl-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+staddl-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+staddl-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+staddl-po
"write; DMB SY; write || staddl; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#2   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | MOV W7,#1      ;
 MOV W2,#2   | STR W7,[X3]    ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+staddl-po.t
$KIT_WRAP ./S+dmb.sy+staddl-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+staddl-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+staddl-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+staddl-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+staddl-popl
"write; DMB SY; write || staddl; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1             ;
 MOV W0,#2   | MOV W0,#1      ;
 STR W0,[X1] | STADDL W0,[X1] ;
 DMB SY      | MOV W7,#1      ;
 MOV W2,#2   | STLR W7,[X3]   ;
 STR W2,[X3] |                ;

exists ([y]=3 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+staddl-popl.t
$KIT_WRAP ./S+dmb.sy+staddl-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+staddl-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swp.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swp.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swp.zr-dmb.ld
"write; DMB SY; write || swp.zr; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#2   | MOV W0,#1       ;
 STR W0,[X1] | SWP W0,WZR,[X1] ;
 DMB SY      | DMB LD          ;
 MOV W2,#2   | MOV W7,#1       ;
 STR W2,[X3] | STR W7,[X3]     ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swp.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+swp.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swp.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swp.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swp.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swp.zr-dmb.sy
"write; DMB SY; write || swp.zr; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#2   | MOV W0,#1       ;
 STR W0,[X1] | SWP W0,WZR,[X1] ;
 DMB SY      | DMB SY          ;
 MOV W2,#2   | MOV W7,#1       ;
 STR W2,[X3] | STR W7,[X3]     ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swp.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+swp.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swp.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swp.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swp.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swp.zr-dsb.ld
"write; DMB SY; write || swp.zr; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#2   | MOV W0,#1       ;
 STR W0,[X1] | SWP W0,WZR,[X1] ;
 DMB SY      | DSB LD          ;
 MOV W2,#2   | MOV W7,#1       ;
 STR W2,[X3] | STR W7,[X3]     ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swp.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+swp.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swp.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swp.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swp.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swp.zr-po
"write; DMB SY; write || swp.zr; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#2   | MOV W0,#1       ;
 STR W0,[X1] | SWP W0,WZR,[X1] ;
 DMB SY      | MOV W7,#1       ;
 MOV W2,#2   | STR W7,[X3]     ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swp.zr-po.t
$KIT_WRAP ./S+dmb.sy+swp.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swp.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swp.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swp.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swp.zr-popl
"write; DMB SY; write || swp.zr; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#2   | MOV W0,#1       ;
 STR W0,[X1] | SWP W0,WZR,[X1] ;
 DMB SY      | MOV W7,#1       ;
 MOV W2,#2   | STLR W7,[X3]    ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swp.zr-popl.t
$KIT_WRAP ./S+dmb.sy+swp.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swp.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpa.reg-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpa.reg-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpa.reg-dmb.ld
"write; DMB SY; write || swpa.reg; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#2   | MOV W0,#1       ;
 STR W0,[X1] | SWPA W0,W5,[X1] ;
 DMB SY      | DMB LD          ;
 MOV W2,#2   | MOV W7,#1       ;
 STR W2,[X3] | STR W7,[X3]     ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpa.reg-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+swpa.reg-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpa.reg-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpa.reg-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpa.reg-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpa.reg-dmb.sy
"write; DMB SY; write || swpa.reg; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#2   | MOV W0,#1       ;
 STR W0,[X1] | SWPA W0,W5,[X1] ;
 DMB SY      | DMB SY          ;
 MOV W2,#2   | MOV W7,#1       ;
 STR W2,[X3] | STR W7,[X3]     ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpa.reg-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+swpa.reg-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpa.reg-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpa.reg-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpa.reg-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpa.reg-dsb.ld
"write; DMB SY; write || swpa.reg; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#2   | MOV W0,#1       ;
 STR W0,[X1] | SWPA W0,W5,[X1] ;
 DMB SY      | DSB LD          ;
 MOV W2,#2   | MOV W7,#1       ;
 STR W2,[X3] | STR W7,[X3]     ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpa.reg-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+swpa.reg-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpa.reg-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpa.reg-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpa.reg-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpa.reg-po
"write; DMB SY; write || swpa.reg; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#2   | MOV W0,#1       ;
 STR W0,[X1] | SWPA W0,W5,[X1] ;
 DMB SY      | MOV W7,#1       ;
 MOV W2,#2   | STR W7,[X3]     ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpa.reg-po.t
$KIT_WRAP ./S+dmb.sy+swpa.reg-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpa.reg-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpa.reg-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpa.reg-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpa.reg-popl
"write; DMB SY; write || swpa.reg; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1              ;
 MOV W0,#2   | MOV W0,#1       ;
 STR W0,[X1] | SWPA W0,W5,[X1] ;
 DMB SY      | MOV W7,#1       ;
 MOV W2,#2   | STLR W7,[X3]    ;
 STR W2,[X3] |                 ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpa.reg-popl.t
$KIT_WRAP ./S+dmb.sy+swpa.reg-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpa.reg-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpa.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpa.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpa.zr-dmb.ld
"write; DMB SY; write || swpa.zr; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | SWPA W0,WZR,[X1] ;
 DMB SY      | DMB LD           ;
 MOV W2,#2   | MOV W7,#1        ;
 STR W2,[X3] | STR W7,[X3]      ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpa.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+swpa.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpa.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpa.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpa.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpa.zr-dmb.sy
"write; DMB SY; write || swpa.zr; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | SWPA W0,WZR,[X1] ;
 DMB SY      | DMB SY           ;
 MOV W2,#2   | MOV W7,#1        ;
 STR W2,[X3] | STR W7,[X3]      ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpa.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+swpa.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpa.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpa.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpa.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpa.zr-dsb.ld
"write; DMB SY; write || swpa.zr; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | SWPA W0,WZR,[X1] ;
 DMB SY      | DSB LD           ;
 MOV W2,#2   | MOV W7,#1        ;
 STR W2,[X3] | STR W7,[X3]      ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpa.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+swpa.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpa.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpa.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpa.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpa.zr-po
"write; DMB SY; write || swpa.zr; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | SWPA W0,WZR,[X1] ;
 DMB SY      | MOV W7,#1        ;
 MOV W2,#2   | STR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpa.zr-po.t
$KIT_WRAP ./S+dmb.sy+swpa.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpa.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpa.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpa.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpa.zr-popl
"write; DMB SY; write || swpa.zr; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | SWPA W0,WZR,[X1] ;
 DMB SY      | MOV W7,#1        ;
 MOV W2,#2   | STLR W7,[X3]     ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpa.zr-popl.t
$KIT_WRAP ./S+dmb.sy+swpa.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpa.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpal.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpal.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpal.zr-dmb.ld
"write; DMB SY; write || swpal.zr; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#2   | MOV W0,#1         ;
 STR W0,[X1] | SWPAL W0,WZR,[X1] ;
 DMB SY      | DMB LD            ;
 MOV W2,#2   | MOV W7,#1         ;
 STR W2,[X3] | STR W7,[X3]       ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpal.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+swpal.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpal.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpal.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpal.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpal.zr-dmb.sy
"write; DMB SY; write || swpal.zr; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#2   | MOV W0,#1         ;
 STR W0,[X1] | SWPAL W0,WZR,[X1] ;
 DMB SY      | DMB SY            ;
 MOV W2,#2   | MOV W7,#1         ;
 STR W2,[X3] | STR W7,[X3]       ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpal.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+swpal.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpal.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpal.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpal.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpal.zr-dsb.ld
"write; DMB SY; write || swpal.zr; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#2   | MOV W0,#1         ;
 STR W0,[X1] | SWPAL W0,WZR,[X1] ;
 DMB SY      | DSB LD            ;
 MOV W2,#2   | MOV W7,#1         ;
 STR W2,[X3] | STR W7,[X3]       ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpal.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+swpal.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpal.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpal.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpal.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpal.zr-po
"write; DMB SY; write || swpal.zr; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#2   | MOV W0,#1         ;
 STR W0,[X1] | SWPAL W0,WZR,[X1] ;
 DMB SY      | MOV W7,#1         ;
 MOV W2,#2   | STR W7,[X3]       ;
 STR W2,[X3] |                   ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpal.zr-po.t
$KIT_WRAP ./S+dmb.sy+swpal.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpal.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpal.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpal.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpal.zr-popl
"write; DMB SY; write || swpal.zr; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1                ;
 MOV W0,#2   | MOV W0,#1         ;
 STR W0,[X1] | SWPAL W0,WZR,[X1] ;
 DMB SY      | MOV W7,#1         ;
 MOV W2,#2   | STLR W7,[X3]      ;
 STR W2,[X3] |                   ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpal.zr-popl.t
$KIT_WRAP ./S+dmb.sy+swpal.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpal.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpl.zr-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpl.zr-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpl.zr-dmb.ld
"write; DMB SY; write || swpl.zr; dmb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | SWPL W0,WZR,[X1] ;
 DMB SY      | DMB LD           ;
 MOV W2,#2   | MOV W7,#1        ;
 STR W2,[X3] | STR W7,[X3]      ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpl.zr-dmb.ld.t
$KIT_WRAP ./S+dmb.sy+swpl.zr-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpl.zr-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpl.zr-dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpl.zr-dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpl.zr-dmb.sy
"write; DMB SY; write || swpl.zr; dmb.sy; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | SWPL W0,WZR,[X1] ;
 DMB SY      | DMB SY           ;
 MOV W2,#2   | MOV W7,#1        ;
 STR W2,[X3] | STR W7,[X3]      ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpl.zr-dmb.sy.t
$KIT_WRAP ./S+dmb.sy+swpl.zr-dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpl.zr-dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpl.zr-dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpl.zr-dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpl.zr-dsb.ld
"write; DMB SY; write || swpl.zr; dsb.ld; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | SWPL W0,WZR,[X1] ;
 DMB SY      | DSB LD           ;
 MOV W2,#2   | MOV W7,#1        ;
 STR W2,[X3] | STR W7,[X3]      ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpl.zr-dsb.ld.t
$KIT_WRAP ./S+dmb.sy+swpl.zr-dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpl.zr-dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpl.zr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpl.zr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpl.zr-po
"write; DMB SY; write || swpl.zr; po; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | SWPL W0,WZR,[X1] ;
 DMB SY      | MOV W7,#1        ;
 MOV W2,#2   | STR W7,[X3]      ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpl.zr-po.t
$KIT_WRAP ./S+dmb.sy+swpl.zr-po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpl.zr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+swpl.zr-popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/S+dmb.sy+swpl.zr-popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+swpl.zr-popl
"write; DMB SY; write || swpl.zr; popl; write"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1               ;
 MOV W0,#2   | MOV W0,#1        ;
 STR W0,[X1] | SWPL W0,WZR,[X1] ;
 DMB SY      | MOV W7,#1        ;
 MOV W2,#2   | STLR W7,[X3]     ;
 STR W2,[X3] |                  ;

exists ([y]=1 /\ [x]=2)
Generated assembler
EOF
cat S+dmb.sy+swpl.zr-popl.t
$KIT_WRAP ./S+dmb.sy+swpl.zr-popl.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+swpl.zr-popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+amo.stadd-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+amo.stadd-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+amo.stadd-dmb.ld+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0            | P1          | P2          ;
 MOV W1,#2     | LDR W1,[X3] | MOV W1,#1   ;
 STADD W1,[X0] | DMB SY      | STR W1,[X0] ;
 DMB LD        | LDR W2,[X0] |             ;
 MOV W2,#1     |             |             ;
 STR W2,[X3]   |             |             ;

exists ([x]=3 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+amo.stadd-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+amo.stadd-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+amo.stadd-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+amo.stadd-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+amo.stadd-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+amo.stadd-dmb.sy+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0            | P1          | P2          ;
 MOV W1,#2     | LDR W1,[X3] | MOV W1,#1   ;
 STADD W1,[X0] | DMB SY      | STR W1,[X0] ;
 DMB SY        | LDR W2,[X0] |             ;
 MOV W2,#1     |             |             ;
 STR W2,[X3]   |             |             ;

exists ([x]=3 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+amo.stadd-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+amo.stadd-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+amo.stadd-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+amo.stclr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+amo.stclr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+amo.stclr-dmb.ld+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0            | P1          | P2          ;
 MOV W1,#2     | LDR W1,[X3] | MOV W1,#1   ;
 STCLR W1,[X0] | DMB SY      | STR W1,[X0] ;
 DMB LD        | LDR W2,[X0] |             ;
 MOV W2,#1     |             |             ;
 STR W2,[X3]   |             |             ;

exists ([x]=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+amo.stclr-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+amo.stclr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+amo.stclr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+amo.stclr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+amo.stclr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+amo.stclr-dmb.sy+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0            | P1          | P2          ;
 MOV W1,#2     | LDR W1,[X3] | MOV W1,#1   ;
 STCLR W1,[X0] | DMB SY      | STR W1,[X0] ;
 DMB SY        | LDR W2,[X0] |             ;
 MOV W2,#1     |             |             ;
 STR W2,[X3]   |             |             ;

exists ([x]=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+amo.stclr-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+amo.stclr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+amo.stclr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+amo.steor-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+amo.steor-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+amo.steor-dmb.ld+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0            | P1          | P2          ;
 MOV W1,#2     | LDR W1,[X3] | MOV W1,#1   ;
 STEOR W1,[X0] | DMB SY      | STR W1,[X0] ;
 DMB LD        | LDR W2,[X0] |             ;
 MOV W2,#1     |             |             ;
 STR W2,[X3]   |             |             ;

exists ([x]=3 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+amo.steor-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+amo.steor-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+amo.steor-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+amo.steor-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+amo.steor-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+amo.steor-dmb.sy+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0            | P1          | P2          ;
 MOV W1,#2     | LDR W1,[X3] | MOV W1,#1   ;
 STEOR W1,[X0] | DMB SY      | STR W1,[X0] ;
 DMB SY        | LDR W2,[X0] |             ;
 MOV W2,#1     |             |             ;
 STR W2,[X3]   |             |             ;

exists ([x]=3 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+amo.steor-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+amo.steor-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+amo.steor-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+amo.stset-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+amo.stset-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+amo.stset-dmb.ld+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0            | P1          | P2          ;
 MOV W1,#2     | LDR W1,[X3] | MOV W1,#1   ;
 STSET W1,[X0] | DMB SY      | STR W1,[X0] ;
 DMB LD        | LDR W2,[X0] |             ;
 MOV W2,#1     |             |             ;
 STR W2,[X3]   |             |             ;

exists ([x]=3 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+amo.stset-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+amo.stset-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+amo.stset-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+amo.stset-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+amo.stset-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+amo.stset-dmb.sy+dmb.sy

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0            | P1          | P2          ;
 MOV W1,#2     | LDR W1,[X3] | MOV W1,#1   ;
 STSET W1,[X0] | DMB SY      | STR W1,[X0] ;
 DMB SY        | LDR W2,[X0] |             ;
 MOV W2,#1     |             |             ;
 STR W2,[X3]   |             |             ;

exists ([x]=3 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+amo.stset-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+amo.stset-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+amo.stset-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+cas.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+cas.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+cas.zr-dmb.ld+dmb.sy
"write || cas.zr; dmb.ld; write || read; DMB SY; read"

{
 [x]=5;
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0           | P1              | P2          ;
 STR WZR,[X1] | MOV W4,#3       | LDR W0,[X1] ;
              | CAS WZR,W4,[X1] | DMB SY      ;
              | DMB LD          | LDR W2,[X3] ;
              | MOV W7,#1       |             ;
              | STR W7,[X3]     |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=5)
Generated assembler
EOF
cat WRC+cas.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+cas.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+cas.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+cas.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+cas.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+cas.zr-dmb.sy+dmb.sy
"write || cas.zr; dmb.sy; write || read; DMB SY; read"

{
 [x]=5;
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0           | P1              | P2          ;
 STR WZR,[X1] | MOV W4,#3       | LDR W0,[X1] ;
              | CAS WZR,W4,[X1] | DMB SY      ;
              | DMB SY          | LDR W2,[X3] ;
              | MOV W7,#1       |             ;
              | STR W7,[X3]     |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=5)
Generated assembler
EOF
cat WRC+cas.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+cas.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+cas.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+cas.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+cas.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+cas.zr-dsb.ld+dmb.sy
"write || cas.zr; dsb.ld; write || read; DMB SY; read"

{
 [x]=5;
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0           | P1              | P2          ;
 STR WZR,[X1] | MOV W4,#3       | LDR W0,[X1] ;
              | CAS WZR,W4,[X1] | DMB SY      ;
              | DSB LD          | LDR W2,[X3] ;
              | MOV W7,#1       |             ;
              | STR W7,[X3]     |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=5)
Generated assembler
EOF
cat WRC+cas.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./WRC+cas.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+cas.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+cas.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+cas.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+cas.zr-po+dmb.sy
"write || cas.zr; po; write || read; DMB SY; read"

{
 [x]=5;
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0           | P1              | P2          ;
 STR WZR,[X1] | MOV W4,#3       | LDR W0,[X1] ;
              | CAS WZR,W4,[X1] | DMB SY      ;
              | MOV W7,#1       | LDR W2,[X3] ;
              | STR W7,[X3]     |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=5)
Generated assembler
EOF
cat WRC+cas.zr-po+dmb.sy.t
$KIT_WRAP ./WRC+cas.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+cas.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+casa.reg-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+casa.reg-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+casa.reg-dmb.ld+dmb.sy
"write || casa.reg; dmb.ld; write || read; DMB SY; read"

{
 [x]=5;
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0           | P1              | P2          ;
 STR WZR,[X1] | MOV W4,#3       | LDR W0,[X1] ;
              | MOV W6,#0       | DMB SY      ;
              | CASA W6,W4,[X1] | LDR W2,[X3] ;
              | DMB LD          |             ;
              | MOV W7,#1       |             ;
              | STR W7,[X3]     |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=5)
Generated assembler
EOF
cat WRC+casa.reg-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+casa.reg-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+casa.reg-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+casa.reg-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+casa.reg-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+casa.reg-dmb.sy+dmb.sy
"write || casa.reg; dmb.sy; write || read; DMB SY; read"

{
 [x]=5;
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0           | P1              | P2          ;
 STR WZR,[X1] | MOV W4,#3       | LDR W0,[X1] ;
              | MOV W6,#0       | DMB SY      ;
              | CASA W6,W4,[X1] | LDR W2,[X3] ;
              | DMB SY          |             ;
              | MOV W7,#1       |             ;
              | STR W7,[X3]     |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=5)
Generated assembler
EOF
cat WRC+casa.reg-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+casa.reg-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+casa.reg-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+casa.reg-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+casa.reg-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+casa.reg-dsb.ld+dmb.sy
"write || casa.reg; dsb.ld; write || read; DMB SY; read"

{
 [x]=5;
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0           | P1              | P2          ;
 STR WZR,[X1] | MOV W4,#3       | LDR W0,[X1] ;
              | MOV W6,#0       | DMB SY      ;
              | CASA W6,W4,[X1] | LDR W2,[X3] ;
              | DSB LD          |             ;
              | MOV W7,#1       |             ;
              | STR W7,[X3]     |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=5)
Generated assembler
EOF
cat WRC+casa.reg-dsb.ld+dmb.sy.t
$KIT_WRAP ./WRC+casa.reg-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+casa.reg-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+casa.reg-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+casa.reg-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+casa.reg-po+dmb.sy
"write || casa.reg; po; write || read; DMB SY; read"

{
 [x]=5;
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0           | P1              | P2          ;
 STR WZR,[X1] | MOV W4,#3       | LDR W0,[X1] ;
              | MOV W6,#0       | DMB SY      ;
              | CASA W6,W4,[X1] | LDR W2,[X3] ;
              | MOV W7,#1       |             ;
              | STR W7,[X3]     |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=5)
Generated assembler
EOF
cat WRC+casa.reg-po+dmb.sy.t
$KIT_WRAP ./WRC+casa.reg-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+casa.reg-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+casa.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+casa.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+casa.zr-dmb.ld+dmb.sy
"write || casa.zr; dmb.ld; write || read; DMB SY; read"

{
 [x]=5;
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0           | P1               | P2          ;
 STR WZR,[X1] | MOV W4,#3        | LDR W0,[X1] ;
              | CASA WZR,W4,[X1] | DMB SY      ;
              | DMB LD           | LDR W2,[X3] ;
              | MOV W7,#1        |             ;
              | STR W7,[X3]      |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=5)
Generated assembler
EOF
cat WRC+casa.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+casa.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+casa.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+casa.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+casa.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+casa.zr-dmb.sy+dmb.sy
"write || casa.zr; dmb.sy; write || read; DMB SY; read"

{
 [x]=5;
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0           | P1               | P2          ;
 STR WZR,[X1] | MOV W4,#3        | LDR W0,[X1] ;
              | CASA WZR,W4,[X1] | DMB SY      ;
              | DMB SY           | LDR W2,[X3] ;
              | MOV W7,#1        |             ;
              | STR W7,[X3]      |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=5)
Generated assembler
EOF
cat WRC+casa.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+casa.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+casa.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+casa.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+casa.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+casa.zr-dsb.ld+dmb.sy
"write || casa.zr; dsb.ld; write || read; DMB SY; read"

{
 [x]=5;
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0           | P1               | P2          ;
 STR WZR,[X1] | MOV W4,#3        | LDR W0,[X1] ;
              | CASA WZR,W4,[X1] | DMB SY      ;
              | DSB LD           | LDR W2,[X3] ;
              | MOV W7,#1        |             ;
              | STR W7,[X3]      |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=5)
Generated assembler
EOF
cat WRC+casa.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./WRC+casa.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+casa.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+casa.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+casa.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+casa.zr-po+dmb.sy
"write || casa.zr; po; write || read; DMB SY; read"

{
 [x]=5;
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0           | P1               | P2          ;
 STR WZR,[X1] | MOV W4,#3        | LDR W0,[X1] ;
              | CASA WZR,W4,[X1] | DMB SY      ;
              | MOV W7,#1        | LDR W2,[X3] ;
              | STR W7,[X3]      |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=5)
Generated assembler
EOF
cat WRC+casa.zr-po+dmb.sy.t
$KIT_WRAP ./WRC+casa.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+casa.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadd.reg-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadd.reg-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadd.reg-dmb.ld+dmb.sy
"write || ldadd.reg; dmb.ld; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1               | P2          ;
 MOV W2,#2   | MOV W0,#1        | LDR W0,[X1] ;
 STR W2,[X1] | LDADD W0,W5,[X1] | DMB SY      ;
             | DMB LD           | LDR W2,[X3] ;
             | MOV W7,#1        |             ;
             | STR W7,[X3]      |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadd.reg-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+ldadd.reg-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadd.reg-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadd.reg-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadd.reg-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadd.reg-dmb.sy+dmb.sy
"write || ldadd.reg; dmb.sy; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1               | P2          ;
 MOV W2,#2   | MOV W0,#1        | LDR W0,[X1] ;
 STR W2,[X1] | LDADD W0,W5,[X1] | DMB SY      ;
             | DMB SY           | LDR W2,[X3] ;
             | MOV W7,#1        |             ;
             | STR W7,[X3]      |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadd.reg-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+ldadd.reg-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadd.reg-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadd.reg-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadd.reg-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadd.reg-dsb.ld+dmb.sy
"write || ldadd.reg; dsb.ld; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1               | P2          ;
 MOV W2,#2   | MOV W0,#1        | LDR W0,[X1] ;
 STR W2,[X1] | LDADD W0,W5,[X1] | DMB SY      ;
             | DSB LD           | LDR W2,[X3] ;
             | MOV W7,#1        |             ;
             | STR W7,[X3]      |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadd.reg-dsb.ld+dmb.sy.t
$KIT_WRAP ./WRC+ldadd.reg-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadd.reg-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadd.reg-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadd.reg-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadd.reg-po+dmb.sy
"write || ldadd.reg; po; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1               | P2          ;
 MOV W2,#2   | MOV W0,#1        | LDR W0,[X1] ;
 STR W2,[X1] | LDADD W0,W5,[X1] | DMB SY      ;
             | MOV W7,#1        | LDR W2,[X3] ;
             | STR W7,[X3]      |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadd.reg-po+dmb.sy.t
$KIT_WRAP ./WRC+ldadd.reg-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadd.reg-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadd.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadd.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadd.zr-dmb.ld+dmb.sy
"write || ldadd.zr; dmb.ld; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1            | P2          ;
 MOV W2,#2   | MOV W0,#1     | LDR W0,[X1] ;
 STR W2,[X1] | STADD W0,[X1] | DMB SY      ;
             | DMB LD        | LDR W2,[X3] ;
             | MOV W7,#1     |             ;
             | STR W7,[X3]   |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadd.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+ldadd.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadd.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadd.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadd.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadd.zr-dmb.sy+dmb.sy
"write || ldadd.zr; dmb.sy; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1            | P2          ;
 MOV W2,#2   | MOV W0,#1     | LDR W0,[X1] ;
 STR W2,[X1] | STADD W0,[X1] | DMB SY      ;
             | DMB SY        | LDR W2,[X3] ;
             | MOV W7,#1     |             ;
             | STR W7,[X3]   |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadd.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+ldadd.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadd.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadd.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadd.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadd.zr-dsb.ld+dmb.sy
"write || ldadd.zr; dsb.ld; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1            | P2          ;
 MOV W2,#2   | MOV W0,#1     | LDR W0,[X1] ;
 STR W2,[X1] | STADD W0,[X1] | DMB SY      ;
             | DSB LD        | LDR W2,[X3] ;
             | MOV W7,#1     |             ;
             | STR W7,[X3]   |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadd.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./WRC+ldadd.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadd.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadd.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadd.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadd.zr-po+dmb.sy
"write || ldadd.zr; po; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1            | P2          ;
 MOV W2,#2   | MOV W0,#1     | LDR W0,[X1] ;
 STR W2,[X1] | STADD W0,[X1] | DMB SY      ;
             | MOV W7,#1     | LDR W2,[X3] ;
             | STR W7,[X3]   |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadd.zr-po+dmb.sy.t
$KIT_WRAP ./WRC+ldadd.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadd.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadda.reg-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadda.reg-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadda.reg-dmb.ld+dmb.sy
"write || ldadda.reg; dmb.ld; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1                | P2          ;
 MOV W2,#2   | MOV W0,#1         | LDR W0,[X1] ;
 STR W2,[X1] | LDADDA W0,W5,[X1] | DMB SY      ;
             | DMB LD            | LDR W2,[X3] ;
             | MOV W7,#1         |             ;
             | STR W7,[X3]       |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadda.reg-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+ldadda.reg-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadda.reg-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadda.reg-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadda.reg-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadda.reg-dmb.sy+dmb.sy
"write || ldadda.reg; dmb.sy; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1                | P2          ;
 MOV W2,#2   | MOV W0,#1         | LDR W0,[X1] ;
 STR W2,[X1] | LDADDA W0,W5,[X1] | DMB SY      ;
             | DMB SY            | LDR W2,[X3] ;
             | MOV W7,#1         |             ;
             | STR W7,[X3]       |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadda.reg-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+ldadda.reg-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadda.reg-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadda.reg-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadda.reg-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadda.reg-dsb.ld+dmb.sy
"write || ldadda.reg; dsb.ld; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1                | P2          ;
 MOV W2,#2   | MOV W0,#1         | LDR W0,[X1] ;
 STR W2,[X1] | LDADDA W0,W5,[X1] | DMB SY      ;
             | DSB LD            | LDR W2,[X3] ;
             | MOV W7,#1         |             ;
             | STR W7,[X3]       |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadda.reg-dsb.ld+dmb.sy.t
$KIT_WRAP ./WRC+ldadda.reg-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadda.reg-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadda.reg-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadda.reg-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadda.reg-po+dmb.sy
"write || ldadda.reg; po; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1                | P2          ;
 MOV W2,#2   | MOV W0,#1         | LDR W0,[X1] ;
 STR W2,[X1] | LDADDA W0,W5,[X1] | DMB SY      ;
             | MOV W7,#1         | LDR W2,[X3] ;
             | STR W7,[X3]       |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadda.reg-po+dmb.sy.t
$KIT_WRAP ./WRC+ldadda.reg-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadda.reg-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadda.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadda.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadda.zr-dmb.ld+dmb.sy
"write || ldadda.zr; dmb.ld; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1                 | P2          ;
 MOV W2,#2   | MOV W0,#1          | LDR W0,[X1] ;
 STR W2,[X1] | LDADDA W0,WZR,[X1] | DMB SY      ;
             | DMB LD             | LDR W2,[X3] ;
             | MOV W7,#1          |             ;
             | STR W7,[X3]        |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadda.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+ldadda.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadda.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadda.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadda.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadda.zr-dmb.sy+dmb.sy
"write || ldadda.zr; dmb.sy; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1                 | P2          ;
 MOV W2,#2   | MOV W0,#1          | LDR W0,[X1] ;
 STR W2,[X1] | LDADDA W0,WZR,[X1] | DMB SY      ;
             | DMB SY             | LDR W2,[X3] ;
             | MOV W7,#1          |             ;
             | STR W7,[X3]        |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadda.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+ldadda.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadda.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadda.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadda.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadda.zr-dsb.ld+dmb.sy
"write || ldadda.zr; dsb.ld; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1                 | P2          ;
 MOV W2,#2   | MOV W0,#1          | LDR W0,[X1] ;
 STR W2,[X1] | LDADDA W0,WZR,[X1] | DMB SY      ;
             | DSB LD             | LDR W2,[X3] ;
             | MOV W7,#1          |             ;
             | STR W7,[X3]        |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadda.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./WRC+ldadda.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadda.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ldadda.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+ldadda.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ldadda.zr-po+dmb.sy
"write || ldadda.zr; po; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1                 | P2          ;
 MOV W2,#2   | MOV W0,#1          | LDR W0,[X1] ;
 STR W2,[X1] | LDADDA W0,WZR,[X1] | DMB SY      ;
             | MOV W7,#1          | LDR W2,[X3] ;
             | STR W7,[X3]        |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+ldadda.zr-po+dmb.sy.t
$KIT_WRAP ./WRC+ldadda.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+ldadda.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+staddl-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+staddl-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+staddl-dmb.ld+dmb.sy
"write || staddl; dmb.ld; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1             | P2          ;
 MOV W2,#2   | MOV W0,#1      | LDR W0,[X1] ;
 STR W2,[X1] | STADDL W0,[X1] | DMB SY      ;
             | DMB LD         | LDR W2,[X3] ;
             | MOV W7,#1      |             ;
             | STR W7,[X3]    |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+staddl-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+staddl-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+staddl-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+staddl-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+staddl-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+staddl-dmb.sy+dmb.sy
"write || staddl; dmb.sy; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1             | P2          ;
 MOV W2,#2   | MOV W0,#1      | LDR W0,[X1] ;
 STR W2,[X1] | STADDL W0,[X1] | DMB SY      ;
             | DMB SY         | LDR W2,[X3] ;
             | MOV W7,#1      |             ;
             | STR W7,[X3]    |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+staddl-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+staddl-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+staddl-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+staddl-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+staddl-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+staddl-dsb.ld+dmb.sy
"write || staddl; dsb.ld; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1             | P2          ;
 MOV W2,#2   | MOV W0,#1      | LDR W0,[X1] ;
 STR W2,[X1] | STADDL W0,[X1] | DMB SY      ;
             | DSB LD         | LDR W2,[X3] ;
             | MOV W7,#1      |             ;
             | STR W7,[X3]    |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+staddl-dsb.ld+dmb.sy.t
$KIT_WRAP ./WRC+staddl-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+staddl-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+staddl-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+staddl-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+staddl-po+dmb.sy
"write || staddl; po; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1             | P2          ;
 MOV W2,#2   | MOV W0,#1      | LDR W0,[X1] ;
 STR W2,[X1] | STADDL W0,[X1] | DMB SY      ;
             | MOV W7,#1      | LDR W2,[X3] ;
             | STR W7,[X3]    |             ;

exists ([x]=3 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+staddl-po+dmb.sy.t
$KIT_WRAP ./WRC+staddl-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+staddl-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+swpa.zr-dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+swpa.zr-dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+swpa.zr-dmb.ld+dmb.sy
"write || swpa.zr; dmb.ld; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1               | P2          ;
 MOV W2,#2   | MOV W0,#1        | LDR W0,[X1] ;
 STR W2,[X1] | SWPA W0,WZR,[X1] | DMB SY      ;
             | DMB LD           | LDR W2,[X3] ;
             | MOV W7,#1        |             ;
             | STR W7,[X3]      |             ;

exists ([x]=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+swpa.zr-dmb.ld+dmb.sy.t
$KIT_WRAP ./WRC+swpa.zr-dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+swpa.zr-dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+swpa.zr-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+swpa.zr-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+swpa.zr-dmb.sy+dmb.sy
"write || swpa.zr; dmb.sy; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1               | P2          ;
 MOV W2,#2   | MOV W0,#1        | LDR W0,[X1] ;
 STR W2,[X1] | SWPA W0,WZR,[X1] | DMB SY      ;
             | DMB SY           | LDR W2,[X3] ;
             | MOV W7,#1        |             ;
             | STR W7,[X3]      |             ;

exists ([x]=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+swpa.zr-dmb.sy+dmb.sy.t
$KIT_WRAP ./WRC+swpa.zr-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+swpa.zr-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+swpa.zr-dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+swpa.zr-dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+swpa.zr-dsb.ld+dmb.sy
"write || swpa.zr; dsb.ld; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1               | P2          ;
 MOV W2,#2   | MOV W0,#1        | LDR W0,[X1] ;
 STR W2,[X1] | SWPA W0,WZR,[X1] | DMB SY      ;
             | DSB LD           | LDR W2,[X3] ;
             | MOV W7,#1        |             ;
             | STR W7,[X3]      |             ;

exists ([x]=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+swpa.zr-dsb.ld+dmb.sy.t
$KIT_WRAP ./WRC+swpa.zr-dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+swpa.zr-dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+swpa.zr-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-noret/WRC+swpa.zr-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+swpa.zr-po+dmb.sy
"write || swpa.zr; po; write || read; DMB SY; read"

{
 0:X1=x;
 1:X1=x; 1:X3=y;
 2:X1=y; 2:X3=x;
}
 P0          | P1               | P2          ;
 MOV W2,#2   | MOV W0,#1        | LDR W0,[X1] ;
 STR W2,[X1] | SWPA W0,WZR,[X1] | DMB SY      ;
             | MOV W7,#1        | LDR W2,[X3] ;
             | STR W7,[X3]      |             ;

exists ([x]=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+swpa.zr-po+dmb.sy.t
$KIT_WRAP ./WRC+swpa.zr-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: WRC+swpa.zr-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/corpus_aarch64-noret corpus/aarch64-noret/2+2W+cas.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+cas.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/2+2W+cas.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+cas.zr-po+dmb.sy.litmus corpus/aarch64-noret/2+2W+casa.reg-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+casa.reg-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/2+2W+casa.reg-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+casa.reg-po+dmb.sy.litmus corpus/aarch64-noret/2+2W+casa.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+casa.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/2+2W+casa.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+casa.zr-po+dmb.sy.litmus corpus/aarch64-noret/2+2W+dmb.sy+dmb.sy-amo.stadd.litmus corpus/aarch64-noret/2+2W+dmb.sy+dmb.sy-amo.stclr.litmus corpus/aarch64-noret/2+2W+dmb.sy+dmb.sy-amo.steor.litmus corpus/aarch64-noret/2+2W+dmb.sy+dmb.sy-amo.stset.litmus corpus/aarch64-noret/2+2W+ldadd.reg-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadd.reg-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadd.reg-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadd.reg-po+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadd.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadd.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadd.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadd.zr-po+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadda.reg-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadda.reg-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadda.reg-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadda.reg-po+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadda.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadda.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadda.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+ldadda.zr-po+dmb.sy.litmus corpus/aarch64-noret/2+2W+staddl-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+staddl-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/2+2W+staddl-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+staddl-po+dmb.sy.litmus corpus/aarch64-noret/2+2W+swpa.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+swpa.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/2+2W+swpa.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/2+2W+swpa.zr-po+dmb.sy.litmus corpus/aarch64-noret/CAS-fail-LB+dmb.sy.litmus corpus/aarch64-noret/CAS-fail-MP+dmb.ld.litmus corpus/aarch64-noret/CAS-fail-SB+dmb.sy.litmus corpus/aarch64-noret/CAS-fail-coRR.litmus corpus/aarch64-noret/CASA-reg-MP.litmus corpus/aarch64-noret/CASA-zr-MP.litmus corpus/aarch64-noret/CASAL-zr-MP.litmus corpus/aarch64-noret/LB+cas.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+cas.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+cas.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+cas.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+cas.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+cas.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+cas.zr-popl+dmb.sy.litmus corpus/aarch64-noret/LB+casa.reg-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+casa.reg-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+casa.reg-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+casa.reg-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+casa.reg-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+casa.reg-po+dmb.sy.litmus corpus/aarch64-noret/LB+casa.reg-popl+dmb.sy.litmus corpus/aarch64-noret/LB+casa.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+casa.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+casa.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+casa.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+casa.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+casa.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+casa.zr-popl+dmb.sy.litmus corpus/aarch64-noret/LB+casal.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+casal.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+casal.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+casal.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+casal.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+casal.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+casal.zr-popl+dmb.sy.litmus corpus/aarch64-noret/LB+casl.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+casl.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+casl.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+casl.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+casl.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+casl.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+casl.zr-popl+dmb.sy.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stadd-dmb.ld.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stadd-dmb.sy.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stadd-dsb.ld.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stadd-dsb.sy.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stadd-po.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stadd-popl.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stclr-dmb.ld.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stclr-dmb.sy.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stclr-dsb.ld.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stclr-dsb.sy.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stclr-po.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stclr-popl.litmus corpus/aarch64-noret/LB+dmb.sy+amo.steor-dmb.ld.litmus corpus/aarch64-noret/LB+dmb.sy+amo.steor-dmb.sy.litmus corpus/aarch64-noret/LB+dmb.sy+amo.steor-dsb.ld.litmus corpus/aarch64-noret/LB+dmb.sy+amo.steor-dsb.sy.litmus corpus/aarch64-noret/LB+dmb.sy+amo.steor-po.litmus corpus/aarch64-noret/LB+dmb.sy+amo.steor-popl.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stset-dmb.ld.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stset-dmb.sy.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stset-dsb.ld.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stset-dsb.sy.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stset-po.litmus corpus/aarch64-noret/LB+dmb.sy+amo.stset-popl.litmus corpus/aarch64-noret/LB+ldadd.reg-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.reg-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.reg-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.reg-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.reg-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.reg-po+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.reg-popl+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+ldadd.zr-popl+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.reg-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.reg-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.reg-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.reg-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.reg-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.reg-po+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.reg-popl+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+ldadda.zr-popl+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddal.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddal.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddal.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddal.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddal.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddal.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddal.zr-popl+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddl.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddl.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddl.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddl.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddl.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddl.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+ldaddl.zr-popl+dmb.sy.litmus corpus/aarch64-noret/LB+ldclr.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldclr.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+ldclr.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldclr.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+ldclr.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+ldclr.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+ldclr.zr-popl+dmb.sy.litmus corpus/aarch64-noret/LB+staddl-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+staddl-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+staddl-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+staddl-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+staddl-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+staddl-po+dmb.sy.litmus corpus/aarch64-noret/LB+staddl-popl+dmb.sy.litmus corpus/aarch64-noret/LB+swp.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+swp.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+swp.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+swp.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+swp.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+swp.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+swp.zr-popl+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.reg-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.reg-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.reg-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.reg-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.reg-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.reg-po+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.reg-popl+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+swpa.zr-popl+dmb.sy.litmus corpus/aarch64-noret/LB+swpal.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+swpal.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+swpal.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+swpal.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+swpal.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+swpal.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+swpal.zr-popl+dmb.sy.litmus corpus/aarch64-noret/LB+swpl.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+swpl.zr-dmb.st+dmb.sy.litmus corpus/aarch64-noret/LB+swpl.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+swpl.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/LB+swpl.zr-dsb.sy+dmb.sy.litmus corpus/aarch64-noret/LB+swpl.zr-po+dmb.sy.litmus corpus/aarch64-noret/LB+swpl.zr-popl+dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stadd-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stadd-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stadd-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stadd-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stadd-po.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stclr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stclr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stclr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stclr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stclr-po.litmus corpus/aarch64-noret/MP+dmb.sy+amo.steor-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+amo.steor-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+amo.steor-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+amo.steor-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+amo.steor-po.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stset-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stset-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stset-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stset-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+amo.stset-po.litmus corpus/aarch64-noret/MP+dmb.sy+cas.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+cas.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+cas.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+cas.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+cas.zr-po.litmus corpus/aarch64-noret/MP+dmb.sy+casa.reg-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+casa.reg-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+casa.reg-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+casa.reg-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+casa.reg-po.litmus corpus/aarch64-noret/MP+dmb.sy+casa.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+casa.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+casa.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+casa.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+casa.zr-po.litmus corpus/aarch64-noret/MP+dmb.sy+casal.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+casal.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+casal.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+casal.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+casal.zr-po.litmus corpus/aarch64-noret/MP+dmb.sy+casl.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+casl.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+casl.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+casl.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+casl.zr-po.litmus corpus/aarch64-noret/MP+dmb.sy+ldadd.reg-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldadd.reg-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldadd.reg-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldadd.reg-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldadd.reg-po.litmus corpus/aarch64-noret/MP+dmb.sy+ldadd.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldadd.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldadd.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldadd.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldadd.zr-po.litmus corpus/aarch64-noret/MP+dmb.sy+ldadda.reg-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldadda.reg-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldadda.reg-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldadda.reg-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldadda.reg-po.litmus corpus/aarch64-noret/MP+dmb.sy+ldadda.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldadda.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldadda.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldadda.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldadda.zr-po.litmus corpus/aarch64-noret/MP+dmb.sy+ldaddal.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldaddal.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldaddal.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldaddal.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldaddal.zr-po.litmus corpus/aarch64-noret/MP+dmb.sy+ldaddl.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldaddl.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldaddl.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldaddl.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldaddl.zr-po.litmus corpus/aarch64-noret/MP+dmb.sy+ldclr.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldclr.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldclr.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+ldclr.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+ldclr.zr-po.litmus corpus/aarch64-noret/MP+dmb.sy+staddl-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+staddl-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+staddl-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+staddl-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+staddl-po.litmus corpus/aarch64-noret/MP+dmb.sy+swp.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+swp.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+swp.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+swp.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+swp.zr-po.litmus corpus/aarch64-noret/MP+dmb.sy+swpa.reg-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+swpa.reg-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+swpa.reg-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+swpa.reg-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+swpa.reg-po.litmus corpus/aarch64-noret/MP+dmb.sy+swpa.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+swpa.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+swpa.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+swpa.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+swpa.zr-po.litmus corpus/aarch64-noret/MP+dmb.sy+swpal.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+swpal.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+swpal.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+swpal.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+swpal.zr-po.litmus corpus/aarch64-noret/MP+dmb.sy+swpl.zr-dmb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+swpl.zr-dmb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+swpl.zr-dsb.ld.litmus corpus/aarch64-noret/MP+dmb.sy+swpl.zr-dsb.sy.litmus corpus/aarch64-noret/MP+dmb.sy+swpl.zr-po.litmus corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.stadd-dmb.ld.litmus corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.stadd-dmb.sy.litmus corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.stclr-dmb.ld.litmus corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.stclr-dmb.sy.litmus corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.steor-dmb.ld.litmus corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.steor-dmb.sy.litmus corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.stset-dmb.ld.litmus corpus/aarch64-noret/R+dmb.sy+dmb.sy-amo.stset-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+amo.stadd-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+amo.stadd-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+amo.stadd-po.litmus corpus/aarch64-noret/S+dmb.sy+amo.stadd-popl.litmus corpus/aarch64-noret/S+dmb.sy+amo.stclr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+amo.stclr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+amo.stclr-po.litmus corpus/aarch64-noret/S+dmb.sy+amo.stclr-popl.litmus corpus/aarch64-noret/S+dmb.sy+amo.steor-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+amo.steor-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+amo.steor-po.litmus corpus/aarch64-noret/S+dmb.sy+amo.steor-popl.litmus corpus/aarch64-noret/S+dmb.sy+amo.stset-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+amo.stset-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+amo.stset-po.litmus corpus/aarch64-noret/S+dmb.sy+amo.stset-popl.litmus corpus/aarch64-noret/S+dmb.sy+cas.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+cas.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+cas.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+cas.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+cas.zr-popl.litmus corpus/aarch64-noret/S+dmb.sy+casa.reg-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+casa.reg-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+casa.reg-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+casa.reg-po.litmus corpus/aarch64-noret/S+dmb.sy+casa.reg-popl.litmus corpus/aarch64-noret/S+dmb.sy+casa.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+casa.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+casa.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+casa.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+casa.zr-popl.litmus corpus/aarch64-noret/S+dmb.sy+casal.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+casal.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+casal.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+casal.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+casal.zr-popl.litmus corpus/aarch64-noret/S+dmb.sy+casl.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+casl.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+casl.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+casl.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+casl.zr-popl.litmus corpus/aarch64-noret/S+dmb.sy+ldadd.reg-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldadd.reg-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+ldadd.reg-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldadd.reg-po.litmus corpus/aarch64-noret/S+dmb.sy+ldadd.reg-popl.litmus corpus/aarch64-noret/S+dmb.sy+ldadd.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldadd.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+ldadd.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldadd.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+ldadd.zr-popl.litmus corpus/aarch64-noret/S+dmb.sy+ldadda.reg-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldadda.reg-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+ldadda.reg-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldadda.reg-po.litmus corpus/aarch64-noret/S+dmb.sy+ldadda.reg-popl.litmus corpus/aarch64-noret/S+dmb.sy+ldadda.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldadda.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+ldadda.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldadda.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+ldadda.zr-popl.litmus corpus/aarch64-noret/S+dmb.sy+ldaddal.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldaddal.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+ldaddal.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldaddal.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+ldaddal.zr-popl.litmus corpus/aarch64-noret/S+dmb.sy+ldaddl.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldaddl.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+ldaddl.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldaddl.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+ldaddl.zr-popl.litmus corpus/aarch64-noret/S+dmb.sy+ldclr.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldclr.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+ldclr.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+ldclr.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+ldclr.zr-popl.litmus corpus/aarch64-noret/S+dmb.sy+staddl-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+staddl-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+staddl-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+staddl-po.litmus corpus/aarch64-noret/S+dmb.sy+staddl-popl.litmus corpus/aarch64-noret/S+dmb.sy+swp.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+swp.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+swp.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+swp.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+swp.zr-popl.litmus corpus/aarch64-noret/S+dmb.sy+swpa.reg-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+swpa.reg-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+swpa.reg-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+swpa.reg-po.litmus corpus/aarch64-noret/S+dmb.sy+swpa.reg-popl.litmus corpus/aarch64-noret/S+dmb.sy+swpa.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+swpa.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+swpa.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+swpa.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+swpa.zr-popl.litmus corpus/aarch64-noret/S+dmb.sy+swpal.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+swpal.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+swpal.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+swpal.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+swpal.zr-popl.litmus corpus/aarch64-noret/S+dmb.sy+swpl.zr-dmb.ld.litmus corpus/aarch64-noret/S+dmb.sy+swpl.zr-dmb.sy.litmus corpus/aarch64-noret/S+dmb.sy+swpl.zr-dsb.ld.litmus corpus/aarch64-noret/S+dmb.sy+swpl.zr-po.litmus corpus/aarch64-noret/S+dmb.sy+swpl.zr-popl.litmus corpus/aarch64-noret/WRC+amo.stadd-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+amo.stadd-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+amo.stclr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+amo.stclr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+amo.steor-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+amo.steor-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+amo.stset-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+amo.stset-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+cas.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+cas.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+cas.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+cas.zr-po+dmb.sy.litmus corpus/aarch64-noret/WRC+casa.reg-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+casa.reg-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+casa.reg-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+casa.reg-po+dmb.sy.litmus corpus/aarch64-noret/WRC+casa.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+casa.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+casa.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+casa.zr-po+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadd.reg-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadd.reg-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadd.reg-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadd.reg-po+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadd.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadd.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadd.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadd.zr-po+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadda.reg-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadda.reg-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadda.reg-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadda.reg-po+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadda.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadda.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadda.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+ldadda.zr-po+dmb.sy.litmus corpus/aarch64-noret/WRC+staddl-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+staddl-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+staddl-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+staddl-po+dmb.sy.litmus corpus/aarch64-noret/WRC+swpa.zr-dmb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+swpa.zr-dmb.sy+dmb.sy.litmus corpus/aarch64-noret/WRC+swpa.zr-dsb.ld+dmb.sy.litmus corpus/aarch64-noret/WRC+swpa.zr-po+dmb.sy.litmus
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
