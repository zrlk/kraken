#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2Wpa+dmb.sy+dmb.syppa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/2+2Wpa+dmb.sy+dmb.syppa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2Wpa+dmb.sy+dmb.syppa

{
 int x[2]={0,0};
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1             ;
 MOV W0,#3   | MOV W0,#2      ;
 STR W0,[X1] | STR W0,[X3]    ;
 DMB SY      | DMB SY         ;
 MOV W2,#1   | MOV W2,#2      ;
 STR W2,[X3] | SUB W4,W2,#1   ;
             | STP W4,W2,[X1] ;

exists (x={3,2} /\ [y]=2)
Generated assembler
EOF
cat 2+2Wpa+dmb.sy+dmb.syppa.t
$KIT_WRAP ./2+2Wpa+dmb.sy+dmb.syppa.exe -q $LITMUSOPTS || echo "KIT: 2+2Wpa+dmb.sy+dmb.syppa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2Wpa+dmb.sy+poppa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/2+2Wpa+dmb.sy+poppa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2Wpa+dmb.sy+poppa

{
 int x[2]={0,0};
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1             ;
 MOV W0,#3   | MOV W0,#2      ;
 STR W0,[X1] | STR W0,[X3]    ;
 DMB SY      | MOV W2,#2      ;
 MOV W2,#1   | SUB W4,W2,#1   ;
 STR W2,[X3] | STP W4,W2,[X1] ;

exists (x={3,2} /\ [y]=2)
Generated assembler
EOF
cat 2+2Wpa+dmb.sy+poppa.t
$KIT_WRAP ./2+2Wpa+dmb.sy+poppa.exe -q $LITMUSOPTS || echo "KIT: 2+2Wpa+dmb.sy+poppa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CAS-fail-wb-co.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/CAS-fail-wb-co.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CAS-fail-wb-co
"A failing CAS: herd also explores a failure that writes the old value back; the outcomes are those without it"

{
 uint64_t x=0;
 0:X4=x; uint64_t 0:X0=0;
 1:X4=x;
 2:X4=x;
}
 P0              | P1          | P2          ;
 MOV X0,#7       | MOV X1,#1   | MOV X1,#2   ;
 MOV X2,#3       | STR X1,[X4] | STR X1,[X4] ;
 CASL X0,X2,[X4] |             |             ;

exists (0:X0=1 /\ [x]=1)
Generated assembler
EOF
cat CAS-fail-wb-co.t
$KIT_WRAP ./CAS-fail-wb-co.exe -q $LITMUSOPTS || echo "KIT: CAS-fail-wb-co.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CAS-fail-wb-coWW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/CAS-fail-wb-coWW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CAS-fail-wb-coWW
"A failing CAS reading P2's first write: its write-back sits immediately after that write in coherence, so it cannot make the first value final after the second"

{
 uint64_t x=0;
 0:X1=x; uint64_t 0:X6=0;
 1:X1=x; uint64_t 1:X0=0; uint64_t 1:X3=0;
 2:X1=x;
}
 P0             | P1          | P2          ;
 MOV X6,#7      | LDR X0,[X1] | MOV X5,#2   ;
 MOV X7,#9      | LDR X3,[X1] | STR X5,[X1] ;
 CAS X6,X7,[X1] |             | MOV X5,#3   ;
                |             | STR X5,[X1] ;

exists (0:X6=2 /\ [x]=2 \/ 1:X0=3 /\ 1:X3=2)
Generated assembler
EOF
cat CAS-fail-wb-coWW.t
$KIT_WRAP ./CAS-fail-wb-coWW.exe -q $LITMUSOPTS || echo "KIT: CAS-fail-wb-coWW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CAS-fail-wb-dep.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/CAS-fail-wb-dep.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CAS-fail-wb-dep
"A failing CAS whose write-back would give P1 a write of x that is not data-after the read of y (W0 reaches the CAS by rfi): herd still forbids, through (addr|data);rfi, so the write-back adds no outcome"

{
 uint64_t x=0;
 uint64_t y=0;
 0:X1=x; 0:X2=y; uint64_t 0:X3=0;
 1:X1=x; 1:X2=y; uint64_t 1:X0=0;
}
 P0             | P1          ;
 LDR X3,[X2]    | LDR X0,[X1] ;
 EOR X4,X3,X3   | DMB SY      ;
 ADD X4,X4,#1   | MOV X5,#1   ;
 STR X4,[X1]    | STR X5,[X2] ;
 MOV X6,#7      |             ;
 MOV X7,#9      |             ;
 CAS X6,X7,[X1] |             ;

exists (0:X3=1 /\ 1:X0=1)
Generated assembler
EOF
cat CAS-fail-wb-dep.t
$KIT_WRAP ./CAS-fail-wb-dep.exe -q $LITMUSOPTS || echo "KIT: CAS-fail-wb-dep.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CAS-fail-wb-mp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/CAS-fail-wb-mp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CAS-fail-wb-mp
"A failing CASL after a store: herd's write-back branch is a release write, which adds no outcome"

{
 uint64_t x=0;
 uint64_t y=0;
 0:X4=x; 0:X5=y; uint64_t 0:X0=0;
 1:X4=x; 1:X5=y; uint64_t 1:X0=0; uint64_t 1:X1=0;
}
 P0              | P1          ;
 MOV X1,#1       | LDR X0,[X4] ;
 STR X1,[X5]     | DMB SY      ;
 MOV X0,#7       | LDR X1,[X5] ;
 MOV X2,#3       |             ;
 CASL X0,X2,[X4] |             ;

exists (1:X0=0 /\ 1:X1=0)
Generated assembler
EOF
cat CAS-fail-wb-mp.t
$KIT_WRAP ./CAS-fail-wb-mp.exe -q $LITMUSOPTS || echo "KIT: CAS-fail-wb-mp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASL-fail-wb-rel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/CASL-fail-wb-rel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASL-fail-wb-rel
"A failing CASL after a store to y: an acquiring reader of x that sees x's value cannot tell the release write-back from the initial write, so it may still miss y"

{
 uint64_t x=5;
 uint64_t y=0;
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y; uint64_t 1:X0=0; uint64_t 1:X3=0;
}
 P0              | P1           ;
 MOV X5,#1       | LDAR X0,[X1] ;
 STR X5,[X2]     | LDR X3,[X2]  ;
 MOV X6,#7       |              ;
 MOV X7,#9       |              ;
 CASL X6,X7,[X1] |              ;

exists (1:X0=5 /\ 1:X3=0)
Generated assembler
EOF
cat CASL-fail-wb-rel.t
$KIT_WRAP ./CASL-fail-wb-rel.exe -q $LITMUSOPTS || echo "KIT: CASL-fail-wb-rel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASP-fail-W.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/CASP-fail-W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASP-fail-W
"CASP of W registers: success and failure against a concurrent write of one half"

{
 uint32_t t[2]={0,0};
 0:X4=t; uint32_t 0:X0=0; uint32_t 0:X1=0;
 1:X4=t;
}
 P0                    | P1             ;
 MOV W0,#0             | MOV W1,#9      ;
 MOV W1,#0             | STR W1,[X4,#4] ;
 MOV W2,#1             |                ;
 MOV W3,#2             |                ;
 CASP W0,W1,W2,W3,[X4] |                ;

exists (0:X0=0 /\ 0:X1=9)
Generated assembler
EOF
cat CASP-fail-W.t
$KIT_WRAP ./CASP-fail-W.exe -q $LITMUSOPTS || echo "KIT: CASP-fail-W.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASP-fail-wb-co.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/CASP-fail-wb-co.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASP-fail-wb-co
"A failing CASPL: herd's write-back branch adds no outcome"

{
 uint64_t t[2]={0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t;
 2:X4=t;
}
 P0                     | P1          | P2             ;
 MOV X0,#7              | MOV X1,#1   | MOV X1,#2      ;
 MOV X1,#7              | STR X1,[X4] | STR X1,[X4,#8] ;
 MOV X2,#3              |             |                ;
 MOV X3,#3              |             |                ;
 CASPL X0,X1,X2,X3,[X4] |             |                ;

exists (0:X0=1 /\ 0:X1=2 /\ t={1,2})
Generated assembler
EOF
cat CASP-fail-wb-co.t
$KIT_WRAP ./CASP-fail-wb-co.exe -q $LITMUSOPTS || echo "KIT: CASP-fail-wb-co.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASP-i128.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/CASP-i128.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASP-i128
"CASP on a 16-byte location: Kraken performs it as two 8-byte halves, which is a mixed-size access it rejects (unsupported)"

{
 __int128 x=0;
 0:X4=x; uint64_t 0:X0=0; uint64_t 0:X1=0;
}
 P0                    ;
 MOV X0,#0             ;
 MOV X1,#0             ;
 MOV X2,#1             ;
 MOV X3,#2             ;
 CASP X0,X1,X2,X3,[X4] ;
 LDXP X6,X7,[X4]       ;

exists (0:X6=1 /\ 0:X7=2)
Generated assembler
EOF
cat CASP-i128.t
$KIT_WRAP ./CASP-i128.exe -q $LITMUSOPTS || echo "KIT: CASP-i128.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASPAL-SB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/CASPAL-SB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASPAL-SB
"Two CASPAL on overlapping pairs: the atomicity of each half"

{
 uint64_t t[3]={0,0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t; uint64_t 1:X0=0; uint64_t 1:X1=0;
}
 P0                      | P1                      ;
 MOV X0,#0               | MOV X0,#0               ;
 MOV X1,#0               | MOV X1,#0               ;
 MOV X2,#1               | MOV X2,#2               ;
 MOV X3,#1               | MOV X3,#2               ;
 CASPAL X0,X1,X2,X3,[X4] | ADD X5,X4,#8            ;
                         | CASPAL X0,X1,X2,X3,[X5] ;

exists (0:X0=0 /\ 0:X1=0 /\ 1:X0=0 /\ 1:X1=0)
Generated assembler
EOF
cat CASPAL-SB.t
$KIT_WRAP ./CASPAL-SB.exe -q $LITMUSOPTS || echo "KIT: CASPAL-SB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-stxr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LB+addr-stxr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-stxr
"Control for LB+data-stxr: an address dependency into a store exclusive does order it"

{
 uint64_t f=0;
 uint64_t x=0;
 0:X5=f; 0:X1=x; uint64_t 0:X0=0;
 1:X5=f; 1:X1=x; uint64_t 1:X2=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X2,[X5] ;
 EOR X9,X0,X0    | DMB SY      ;
 ADD X5,X5,X9    | MOV X4,#1   ;
 MOV X3,#1       | STR X4,[X1] ;
 LDXR X6,[X5]    |             ;
 STXR W8,X3,[X5] |             ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+addr-stxr.t
$KIT_WRAP ./LB+addr-stxr.exe -q $LITMUSOPTS || echo "KIT: LB+addr-stxr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-cas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LB+data-cas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-cas
"Control for LB+data-stxr: CAS's new value is a data dependency"

{
 uint64_t t[2]={0,0};
 uint64_t x=0;
 0:X5=t; 0:X1=x; uint64_t 0:X0=0;
 1:X5=t; 1:X1=x; uint64_t 1:X2=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X2,[X5] ;
 MOV X6,#0      | DMB SY      ;
 CAS X6,X0,[X5] | MOV X4,#1   ;
                | STR X4,[X1] ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+data-cas.t
$KIT_WRAP ./LB+data-cas.exe -q $LITMUSOPTS || echo "KIT: LB+data-cas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-casp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LB+data-casp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-casp
"Control for LB+data-stxr: CASP's new values are data dependencies"

{
 uint64_t t[2]={0,0};
 uint64_t x=0;
 0:X5=t; 0:X1=x; uint64_t 0:X0=0;
 1:X5=t; 1:X1=x; uint64_t 1:X2=0;
}
 P0                    | P1          ;
 LDR X0,[X1]           | LDR X2,[X5] ;
 MOV X6,#0             | DMB SY      ;
 MOV X7,#0             | MOV X4,#1   ;
 MOV X8,X0             | STR X4,[X1] ;
 MOV X9,X0             |             ;
 CASP X6,X7,X8,X9,[X5] |             ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+data-casp.t
$KIT_WRAP ./LB+data-casp.exe -q $LITMUSOPTS || echo "KIT: LB+data-casp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-stlxr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LB+data-stlxr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-stlxr
"Control for LB+data-stxr: a release store exclusive is ordered after the earlier load by its release"

{
 uint64_t t[2]={0,0};
 uint64_t x=0;
 0:X5=t; 0:X1=x; uint64_t 0:X0=0;
 1:X5=t; 1:X1=x; uint64_t 1:X2=0;
}
 P0               | P1          ;
 LDR X0,[X1]      | LDR X2,[X5] ;
 LDXR X6,[X5]     | DMB SY      ;
 STLXR W8,X0,[X5] | MOV X4,#1   ;
                  | STR X4,[X1] ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+data-stlxr.t
$KIT_WRAP ./LB+data-stlxr.exe -q $LITMUSOPTS || echo "KIT: LB+data-stlxr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-stp-arr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LB+data-stp-arr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-stp-arr
"Control for LB+data-stxp-arr: STP's data registers are data dependencies"

{
 uint64_t t[2]={0,0};
 uint64_t x=0;
 0:X5=t; 0:X1=x; uint64_t 0:X0=0;
 1:X5=t; 1:X1=x; uint64_t 1:X2=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X2,[X5] ;
 STP X0,X0,[X5] | DMB SY      ;
                | MOV X4,#1   ;
                | STR X4,[X1] ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+data-stp-arr.t
$KIT_WRAP ./LB+data-stp-arr.exe -q $LITMUSOPTS || echo "KIT: LB+data-stp-arr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-swp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LB+data-swp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-swp
"Control for LB+data-stxr: SWP's stored value is a data dependency"

{
 uint64_t t[2]={0,0};
 uint64_t x=0;
 0:X5=t; 0:X1=x; uint64_t 0:X0=0;
 1:X5=t; 1:X1=x; uint64_t 1:X2=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X2,[X5] ;
 MOV X6,#0      | DMB SY      ;
 SWP X0,X6,[X5] | MOV X4,#1   ;
                | STR X4,[X1] ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+data-swp.t
$KIT_WRAP ./LB+data-swp.exe -q $LITMUSOPTS || echo "KIT: LB+data-swp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+fdata-stp-arr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LB+fdata-stp-arr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+fdata-stp-arr
"Control for LB+fdata-stxp-arr: STP keeps the false data dependency"

{
 uint64_t fa[2]={0,0};
 uint64_t x=0;
 0:X5=fa; 0:X1=x; uint64_t 0:X0=0;
 1:X5=fa; 1:X1=x; uint64_t 1:X2=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X2,[X5] ;
 EOR X9,X0,X0   | DMB SY      ;
 ADD X9,X9,#1   | MOV X4,#1   ;
 MOV X6,#0      | STR X4,[X1] ;
 STP X9,X9,[X5] |             ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+fdata-stp-arr.t
$KIT_WRAP ./LB+fdata-stp-arr.exe -q $LITMUSOPTS || echo "KIT: LB+fdata-stp-arr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+fdata-str.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LB+fdata-str.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+fdata-str
"Control for LB+fdata-stxr: a plain STR keeps the false data dependency"

{
 uint64_t f=0;
 uint64_t x=0;
 0:X5=f; 0:X1=x; uint64_t 0:X0=0;
 1:X5=f; 1:X1=x; uint64_t 1:X2=0;
}
 P0           | P1          ;
 LDR X0,[X1]  | LDR X2,[X5] ;
 EOR X9,X0,X0 | DMB SY      ;
 ADD X9,X9,#1 | MOV X4,#1   ;
 MOV X6,#0    | STR X4,[X1] ;
 STR X9,[X5]  |             ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+fdata-str.t
$KIT_WRAP ./LB+fdata-str.exe -q $LITMUSOPTS || echo "KIT: LB+fdata-str.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+fdata-stxp-arr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LB+fdata-stxp-arr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+fdata-stxp-arr
"STXP of a value with a false data dependency on the earlier load (array halves): no dependency, LB allowed"

{
 uint64_t fa[2]={0,0};
 uint64_t x=0;
 0:X5=fa; 0:X1=x; uint64_t 0:X0=0;
 1:X5=fa; 1:X1=x; uint64_t 1:X2=0;
}
 P0                 | P1          ;
 LDR X0,[X1]        | LDR X2,[X5] ;
 EOR X9,X0,X0       | DMB SY      ;
 ADD X9,X9,#1       | MOV X4,#1   ;
 LDXP X6,X7,[X5]    | STR X4,[X1] ;
 STXP W8,X9,X9,[X5] |             ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+fdata-stxp-arr.t
$KIT_WRAP ./LB+fdata-stxp-arr.exe -q $LITMUSOPTS || echo "KIT: LB+fdata-stxp-arr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+fdata-stxp-i128.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LB+fdata-stxp-i128.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+fdata-stxp-i128
"STXP of a value with a false data dependency on the earlier load (16-byte location): no dependency, LB allowed"

{
 __int128 f=0;
 uint64_t x=0;
 0:X5=f; 0:X1=x; uint64_t 0:X0=0;
 1:X5=f; 1:X1=x; uint64_t 1:X2=0; uint64_t 1:X3=0;
}
 P0                 | P1              ;
 LDR X0,[X1]        | LDXP X2,X3,[X5] ;
 EOR X9,X0,X0       | DMB SY          ;
 ADD X9,X9,#1       | MOV X4,#1       ;
 LDXP X6,X7,[X5]    | STR X4,[X1]     ;
 STXP W8,X9,X9,[X5] |                 ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+fdata-stxp-i128.t
$KIT_WRAP ./LB+fdata-stxp-i128.exe -q $LITMUSOPTS || echo "KIT: LB+fdata-stxp-i128.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+fdata-stxr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LB+fdata-stxr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+fdata-stxr
"STXR of a value with a false data dependency on the earlier load: herd's read_reg_ord gives no dependency, so LB is allowed"

{
 uint64_t f=0;
 uint64_t x=0;
 0:X5=f; 0:X1=x; uint64_t 0:X0=0;
 1:X5=f; 1:X1=x; uint64_t 1:X2=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X2,[X5] ;
 EOR X9,X0,X0    | DMB SY      ;
 ADD X9,X9,#1    | MOV X4,#1   ;
 LDXR X6,[X5]    | STR X4,[X1] ;
 STXR W8,X9,[X5] |             ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+fdata-stxr.t
$KIT_WRAP ./LB+fdata-stxr.exe -q $LITMUSOPTS || echo "KIT: LB+fdata-stxr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+po-stxp-i128.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LB+po-stxp-i128.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+po-stxp-i128
"Control for LB+data-stxp-i128: STXP of a constant does not depend on the earlier load"

{
 __int128 f=0;
 uint64_t x=0;
 0:X5=f; 0:X1=x; uint64_t 0:X0=0;
 1:X5=f; 1:X1=x; uint64_t 1:X2=0; uint64_t 1:X3=0;
}
 P0                 | P1              ;
 LDR X0,[X1]        | LDXP X2,X3,[X5] ;
 MOV X9,#1          | DMB SY          ;
 LDXP X6,X7,[X5]    | MOV X4,#1       ;
 STXP W8,X9,X9,[X5] | STR X4,[X1]     ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+po-stxp-i128.t
$KIT_WRAP ./LB+po-stxp-i128.exe -q $LITMUSOPTS || echo "KIT: LB+po-stxp-i128.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LBpa+dmb.sy+dmb.syppa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LBpa+dmb.sy+dmb.syppa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LBpa+dmb.sy+dmb.syppa

{
 int x[2]={0,0};
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1             ;
 LDR W1,[X0] | LDR W1,[X3]    ;
 DMB SY      | DMB SY         ;
 MOV W2,#1   | MOV W2,#2      ;
 STR W2,[X3] | SUB W4,W2,#1   ;
             | STP W4,W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LBpa+dmb.sy+dmb.syppa.t
$KIT_WRAP ./LBpa+dmb.sy+dmb.syppa.exe -q $LITMUSOPTS || echo "KIT: LBpa+dmb.sy+dmb.syppa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LBpa+dmb.sy+poppa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LBpa+dmb.sy+poppa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LBpa+dmb.sy+poppa

{
 int x[2]={0,0};
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1             ;
 LDR W1,[X0] | LDR W1,[X3]    ;
 DMB SY      | MOV W2,#2      ;
 MOV W2,#1   | SUB W4,W2,#1   ;
 STR W2,[X3] | STP W4,W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LBpa+dmb.sy+poppa.t
$KIT_WRAP ./LBpa+dmb.sy+poppa.exe -q $LITMUSOPTS || echo "KIT: LBpa+dmb.sy+poppa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LBpa+dmb.syppa+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LBpa+dmb.syppa+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LBpa+dmb.syppa+po

{
 int y[2]={0,0};
 0:X0=x; 0:X2=y;
 1:X0=x; 1:X2=y;
}
 P0             | P1          ;
 LDR W1,[X0]    | LDR W1,[X2] ;
 DMB SY         | MOV W3,#1   ;
 MOV W3,#2      | STR W3,[X0] ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LBpa+dmb.syppa+po.t
$KIT_WRAP ./LBpa+dmb.syppa+po.exe -q $LITMUSOPTS || echo "KIT: LBpa+dmb.syppa+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LBpa+po+poppa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LBpa+po+poppa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LBpa+po+poppa

{
 int x[2]={0,0};
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1             ;
 LDR W1,[X0] | LDR W1,[X3]    ;
 MOV W2,#1   | MOV W2,#2      ;
 STR W2,[X3] | SUB W4,W2,#1   ;
             | STP W4,W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LBpa+po+poppa.t
$KIT_WRAP ./LBpa+po+poppa.exe -q $LITMUSOPTS || echo "KIT: LBpa+po+poppa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LDAXP-STLXP-i128-MP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LDAXP-STLXP-i128-MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LDAXP-STLXP-i128-MP
"Release STLXP of a 16-byte location after a data write, acquire LDAXP reading it"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X2=0; uint64_t 1:X3=0; uint64_t 1:X4=0;
}
 P0                  | P1               ;
 MOV X0,#1           | LDAXP X2,X3,[X5] ;
 STR X0,[X6]         | LDR X4,[X6]      ;
 LDXP X8,X9,[X5]     |                  ;
 STLXP W7,X0,X0,[X5] |                  ;

exists (1:X2=1 /\ 1:X4=0)
Generated assembler
EOF
cat LDAXP-STLXP-i128-MP.t
$KIT_WRAP ./LDAXP-STLXP-i128-MP.exe -q $LITMUSOPTS || echo "KIT: LDAXP-STLXP-i128-MP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LDXP-STXP-i128-2thr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LDXP-STXP-i128-2thr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LDXP-STXP-i128-2thr
"Two exclusive pairs on one 16-byte location (L031 on __int128): at most one succeeds over the same value"

{
 __int128 x=0;
 0:X2=x; uint64_t 0:X3=0; uint64_t 0:X4=0;
 1:X2=x; uint64_t 1:X3=0; uint64_t 1:X4=0;
}
 P0                 | P1                 ;
 MOV X0,#1          | MOV X0,#3          ;
 MOV X1,#2          | MOV X1,#4          ;
 LDXP X3,X4,[X2]    | LDXP X3,X4,[X2]    ;
 STXP W9,X0,X1,[X2] | STXP W9,X0,X1,[X2] ;

exists (0:X9=0 /\ 1:X9=0 /\ 0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat LDXP-STXP-i128-2thr.t
$KIT_WRAP ./LDXP-STXP-i128-2thr.exe -q $LITMUSOPTS || echo "KIT: LDXP-STXP-i128-2thr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LDXP-W-i64.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/LDXP-W-i64.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LDXP-W-i64
"LDXP/STXP of two W registers on an 8-byte location: one access"

{
 uint64_t x=0;
 0:X5=x;
 1:X5=x; uint32_t 1:X2=0; uint32_t 1:X3=0;
}
 P0                 | P1              ;
 MOV W0,#1          | LDXP W2,W3,[X5] ;
 MOV W1,#2          |                 ;
 LDXP W6,W7,[X5]    |                 ;
 STXP W8,W0,W1,[X5] |                 ;

exists (1:X2=1 /\ 1:X3=0)
Generated assembler
EOF
cat LDXP-W-i64.t
$KIT_WRAP ./LDXP-W-i64.exe -q $LITMUSOPTS || echo "KIT: LDXP-W-i64.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MIX-i128-ldxp-str.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MIX-i128-ldxp-str.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MIX-i128-ldxp-str
"A 16-byte location read by LDXP and written by a plain 8-byte STR to its high half: Kraken must not be stricter than herd (mixed sizes)"

{
 __int128 x=0;
 0:X5=x; uint64_t 0:X2=0; uint64_t 0:X3=0;
 1:X5=x;
}
 P0              | P1             ;
 LDXP X2,X3,[X5] | MOV X0,#1      ;
                 | STR X0,[X5,#8] ;

exists (0:X2=0 /\ 0:X3=1)
Generated assembler
EOF
cat MIX-i128-ldxp-str.t
$KIT_WRAP ./MIX-i128-ldxp-str.exe -q $LITMUSOPTS || echo "KIT: MIX-i128-ldxp-str.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MIX-i128-stxp-ldr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MIX-i128-stxp-ldr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MIX-i128-stxp-ldr
"A 16-byte location written by STXP and read by plain 8-byte LDRs of each half"

{
 __int128 x=0;
 0:X5=x;
 1:X5=x; uint64_t 1:X2=0; uint64_t 1:X3=0;
}
 P0                 | P1             ;
 MOV X0,#1          | LDR X3,[X5,#8] ;
 MOV X1,#2          | DMB SY         ;
 LDXP X6,X7,[X5]    | LDR X2,[X5]    ;
 STXP W8,X0,X1,[X5] |                ;

exists (1:X3=2 /\ 1:X2=0)
Generated assembler
EOF
cat MIX-i128-stxp-ldr.t
$KIT_WRAP ./MIX-i128-stxp-ldr.exe -q $LITMUSOPTS || echo "KIT: MIX-i128-stxp-ldr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+casp+dmb.sy-wr01.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+casp+dmb.sy-wr01.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+casp+dmb.sy-wr01
"The two writes of a successful CASP are unordered: an observer may see t[0] written and t[1] not"

{
 uint64_t t[2]={0,0};
 0:X4=t;
 1:X4=t; uint64_t 1:X0=0; uint64_t 1:X1=0;
}
 P0                    | P1           ;
 MOV X0,#0             | ADD X5,X4,#0 ;
 MOV X1,#0             | ADD X6,X4,#8 ;
 MOV X2,#1             | LDR X0,[X5]  ;
 MOV X3,#1             | DMB SY       ;
 CASP X0,X1,X2,X3,[X4] | LDR X1,[X6]  ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+casp+dmb.sy-wr01.t
$KIT_WRAP ./MP+casp+dmb.sy-wr01.exe -q $LITMUSOPTS || echo "KIT: MP+casp+dmb.sy-wr01.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+casp+dmb.sy-wr10.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+casp+dmb.sy-wr10.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+casp+dmb.sy-wr10
"The two writes of a successful CASP are unordered: an observer may see t[1] written and t[0] not"

{
 uint64_t t[2]={0,0};
 0:X4=t;
 1:X4=t; uint64_t 1:X0=0; uint64_t 1:X1=0;
}
 P0                    | P1           ;
 MOV X0,#0             | ADD X5,X4,#8 ;
 MOV X1,#0             | ADD X6,X4,#0 ;
 MOV X2,#1             | LDR X0,[X5]  ;
 MOV X3,#1             | DMB SY       ;
 CASP X0,X1,X2,X3,[X4] | LDR X1,[X6]  ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+casp+dmb.sy-wr10.t
$KIT_WRAP ./MP+casp+dmb.sy-wr10.exe -q $LITMUSOPTS || echo "KIT: MP+casp+dmb.sy-wr10.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+caspa+dmb.sy-wr01.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+caspa+dmb.sy-wr01.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+caspa+dmb.sy-wr01
"The two writes of a successful CASPA are unordered: an observer may see t[0] written and t[1] not"

{
 uint64_t t[2]={0,0};
 0:X4=t;
 1:X4=t; uint64_t 1:X0=0; uint64_t 1:X1=0;
}
 P0                     | P1           ;
 MOV X0,#0              | ADD X5,X4,#0 ;
 MOV X1,#0              | ADD X6,X4,#8 ;
 MOV X2,#1              | LDR X0,[X5]  ;
 MOV X3,#1              | DMB SY       ;
 CASPA X0,X1,X2,X3,[X4] | LDR X1,[X6]  ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+caspa+dmb.sy-wr01.t
$KIT_WRAP ./MP+caspa+dmb.sy-wr01.exe -q $LITMUSOPTS || echo "KIT: MP+caspa+dmb.sy-wr01.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+caspa+dmb.sy-wr10.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+caspa+dmb.sy-wr10.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+caspa+dmb.sy-wr10
"The two writes of a successful CASPA are unordered: an observer may see t[1] written and t[0] not"

{
 uint64_t t[2]={0,0};
 0:X4=t;
 1:X4=t; uint64_t 1:X0=0; uint64_t 1:X1=0;
}
 P0                     | P1           ;
 MOV X0,#0              | ADD X5,X4,#8 ;
 MOV X1,#0              | ADD X6,X4,#0 ;
 MOV X2,#1              | LDR X0,[X5]  ;
 MOV X3,#1              | DMB SY       ;
 CASPA X0,X1,X2,X3,[X4] | LDR X1,[X6]  ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+caspa+dmb.sy-wr10.t
$KIT_WRAP ./MP+caspa+dmb.sy-wr10.exe -q $LITMUSOPTS || echo "KIT: MP+caspa+dmb.sy-wr10.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+caspal+dmb.sy-wr01.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+caspal+dmb.sy-wr01.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+caspal+dmb.sy-wr01
"The two writes of a successful CASPAL are unordered: an observer may see t[0] written and t[1] not"

{
 uint64_t t[2]={0,0};
 0:X4=t;
 1:X4=t; uint64_t 1:X0=0; uint64_t 1:X1=0;
}
 P0                      | P1           ;
 MOV X0,#0               | ADD X5,X4,#0 ;
 MOV X1,#0               | ADD X6,X4,#8 ;
 MOV X2,#1               | LDR X0,[X5]  ;
 MOV X3,#1               | DMB SY       ;
 CASPAL X0,X1,X2,X3,[X4] | LDR X1,[X6]  ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+caspal+dmb.sy-wr01.t
$KIT_WRAP ./MP+caspal+dmb.sy-wr01.exe -q $LITMUSOPTS || echo "KIT: MP+caspal+dmb.sy-wr01.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+caspal+dmb.sy-wr10.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+caspal+dmb.sy-wr10.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+caspal+dmb.sy-wr10
"The two writes of a successful CASPAL are unordered: an observer may see t[1] written and t[0] not"

{
 uint64_t t[2]={0,0};
 0:X4=t;
 1:X4=t; uint64_t 1:X0=0; uint64_t 1:X1=0;
}
 P0                      | P1           ;
 MOV X0,#0               | ADD X5,X4,#8 ;
 MOV X1,#0               | ADD X6,X4,#0 ;
 MOV X2,#1               | LDR X0,[X5]  ;
 MOV X3,#1               | DMB SY       ;
 CASPAL X0,X1,X2,X3,[X4] | LDR X1,[X6]  ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+caspal+dmb.sy-wr10.t
$KIT_WRAP ./MP+caspal+dmb.sy-wr10.exe -q $LITMUSOPTS || echo "KIT: MP+caspal+dmb.sy-wr10.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+caspl+dmb.sy-wr01.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+caspl+dmb.sy-wr01.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+caspl+dmb.sy-wr01
"The two writes of a successful CASPL are unordered: an observer may see t[0] written and t[1] not"

{
 uint64_t t[2]={0,0};
 0:X4=t;
 1:X4=t; uint64_t 1:X0=0; uint64_t 1:X1=0;
}
 P0                     | P1           ;
 MOV X0,#0              | ADD X5,X4,#0 ;
 MOV X1,#0              | ADD X6,X4,#8 ;
 MOV X2,#1              | LDR X0,[X5]  ;
 MOV X3,#1              | DMB SY       ;
 CASPL X0,X1,X2,X3,[X4] | LDR X1,[X6]  ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+caspl+dmb.sy-wr01.t
$KIT_WRAP ./MP+caspl+dmb.sy-wr01.exe -q $LITMUSOPTS || echo "KIT: MP+caspl+dmb.sy-wr01.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+caspl+dmb.sy-wr10.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+caspl+dmb.sy-wr10.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+caspl+dmb.sy-wr10
"The two writes of a successful CASPL are unordered: an observer may see t[1] written and t[0] not"

{
 uint64_t t[2]={0,0};
 0:X4=t;
 1:X4=t; uint64_t 1:X0=0; uint64_t 1:X1=0;
}
 P0                     | P1           ;
 MOV X0,#0              | ADD X5,X4,#8 ;
 MOV X1,#0              | ADD X6,X4,#0 ;
 MOV X2,#1              | LDR X0,[X5]  ;
 MOV X3,#1              | DMB SY       ;
 CASPL X0,X1,X2,X3,[X4] | LDR X1,[X6]  ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+caspl+dmb.sy-wr10.t
$KIT_WRAP ./MP+caspl+dmb.sy-wr10.exe -q $LITMUSOPTS || echo "KIT: MP+caspl+dmb.sy-wr10.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casp-rd01.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+dmb.sy+casp-rd01.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casp-rd01
"CASP reads both halves unordered: it may see the later write (t[1]) and miss the earlier one (t[0])"

{
 uint64_t t[2]={0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t;
}
 P0                    | P1           ;
 MOV X0,#5             | MOV X1,#1    ;
 MOV X1,#5             | ADD X5,X4,#0 ;
 MOV X2,#7             | ADD X6,X4,#8 ;
 MOV X3,#7             | STR X1,[X5]  ;
 CASP X0,X1,X2,X3,[X4] | DMB SY       ;
                       | STR X1,[X6]  ;

exists (0:X0=0 /\ 0:X1=1)
Generated assembler
EOF
cat MP+dmb.sy+casp-rd01.t
$KIT_WRAP ./MP+dmb.sy+casp-rd01.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casp-rd01.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casp-rd10.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+dmb.sy+casp-rd10.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casp-rd10
"CASP reads both halves unordered: it may see the later write (t[0]) and miss the earlier one (t[1])"

{
 uint64_t t[2]={0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t;
}
 P0                    | P1           ;
 MOV X0,#5             | MOV X1,#1    ;
 MOV X1,#5             | ADD X5,X4,#8 ;
 MOV X2,#7             | ADD X6,X4,#0 ;
 MOV X3,#7             | STR X1,[X5]  ;
 CASP X0,X1,X2,X3,[X4] | DMB SY       ;
                       | STR X1,[X6]  ;

exists (0:X0=1 /\ 0:X1=0)
Generated assembler
EOF
cat MP+dmb.sy+casp-rd10.t
$KIT_WRAP ./MP+dmb.sy+casp-rd10.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casp-rd10.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+caspa-rd01.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+dmb.sy+caspa-rd01.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+caspa-rd01
"CASPA reads both halves unordered: it may see the later write (t[1]) and miss the earlier one (t[0])"

{
 uint64_t t[2]={0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t;
}
 P0                     | P1           ;
 MOV X0,#5              | MOV X1,#1    ;
 MOV X1,#5              | ADD X5,X4,#0 ;
 MOV X2,#7              | ADD X6,X4,#8 ;
 MOV X3,#7              | STR X1,[X5]  ;
 CASPA X0,X1,X2,X3,[X4] | DMB SY       ;
                        | STR X1,[X6]  ;

exists (0:X0=0 /\ 0:X1=1)
Generated assembler
EOF
cat MP+dmb.sy+caspa-rd01.t
$KIT_WRAP ./MP+dmb.sy+caspa-rd01.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+caspa-rd01.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+caspa-rd10.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+dmb.sy+caspa-rd10.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+caspa-rd10
"CASPA reads both halves unordered: it may see the later write (t[0]) and miss the earlier one (t[1])"

{
 uint64_t t[2]={0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t;
}
 P0                     | P1           ;
 MOV X0,#5              | MOV X1,#1    ;
 MOV X1,#5              | ADD X5,X4,#8 ;
 MOV X2,#7              | ADD X6,X4,#0 ;
 MOV X3,#7              | STR X1,[X5]  ;
 CASPA X0,X1,X2,X3,[X4] | DMB SY       ;
                        | STR X1,[X6]  ;

exists (0:X0=1 /\ 0:X1=0)
Generated assembler
EOF
cat MP+dmb.sy+caspa-rd10.t
$KIT_WRAP ./MP+dmb.sy+caspa-rd10.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+caspa-rd10.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+caspal-rd01.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+dmb.sy+caspal-rd01.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+caspal-rd01
"CASPAL reads both halves unordered: it may see the later write (t[1]) and miss the earlier one (t[0])"

{
 uint64_t t[2]={0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t;
}
 P0                      | P1           ;
 MOV X0,#5               | MOV X1,#1    ;
 MOV X1,#5               | ADD X5,X4,#0 ;
 MOV X2,#7               | ADD X6,X4,#8 ;
 MOV X3,#7               | STR X1,[X5]  ;
 CASPAL X0,X1,X2,X3,[X4] | DMB SY       ;
                         | STR X1,[X6]  ;

exists (0:X0=0 /\ 0:X1=1)
Generated assembler
EOF
cat MP+dmb.sy+caspal-rd01.t
$KIT_WRAP ./MP+dmb.sy+caspal-rd01.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+caspal-rd01.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+caspal-rd10.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+dmb.sy+caspal-rd10.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+caspal-rd10
"CASPAL reads both halves unordered: it may see the later write (t[0]) and miss the earlier one (t[1])"

{
 uint64_t t[2]={0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t;
}
 P0                      | P1           ;
 MOV X0,#5               | MOV X1,#1    ;
 MOV X1,#5               | ADD X5,X4,#8 ;
 MOV X2,#7               | ADD X6,X4,#0 ;
 MOV X3,#7               | STR X1,[X5]  ;
 CASPAL X0,X1,X2,X3,[X4] | DMB SY       ;
                         | STR X1,[X6]  ;

exists (0:X0=1 /\ 0:X1=0)
Generated assembler
EOF
cat MP+dmb.sy+caspal-rd10.t
$KIT_WRAP ./MP+dmb.sy+caspal-rd10.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+caspal-rd10.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+caspl-rd01.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+dmb.sy+caspl-rd01.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+caspl-rd01
"CASPL reads both halves unordered: it may see the later write (t[1]) and miss the earlier one (t[0])"

{
 uint64_t t[2]={0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t;
}
 P0                     | P1           ;
 MOV X0,#5              | MOV X1,#1    ;
 MOV X1,#5              | ADD X5,X4,#0 ;
 MOV X2,#7              | ADD X6,X4,#8 ;
 MOV X3,#7              | STR X1,[X5]  ;
 CASPL X0,X1,X2,X3,[X4] | DMB SY       ;
                        | STR X1,[X6]  ;

exists (0:X0=0 /\ 0:X1=1)
Generated assembler
EOF
cat MP+dmb.sy+caspl-rd01.t
$KIT_WRAP ./MP+dmb.sy+caspl-rd01.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+caspl-rd01.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+caspl-rd10.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+dmb.sy+caspl-rd10.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+caspl-rd10
"CASPL reads both halves unordered: it may see the later write (t[0]) and miss the earlier one (t[1])"

{
 uint64_t t[2]={0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t;
}
 P0                     | P1           ;
 MOV X0,#5              | MOV X1,#1    ;
 MOV X1,#5              | ADD X5,X4,#8 ;
 MOV X2,#7              | ADD X6,X4,#0 ;
 MOV X3,#7              | STR X1,[X5]  ;
 CASPL X0,X1,X2,X3,[X4] | DMB SY       ;
                        | STR X1,[X6]  ;

exists (0:X0=1 /\ 0:X1=0)
Generated assembler
EOF
cat MP+dmb.sy+caspl-rd10.t
$KIT_WRAP ./MP+dmb.sy+caspl-rd10.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+caspl-rd10.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldaxp-arr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+dmb.sy+ldaxp-arr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldaxp-arr
"LDAXP of two array elements: both halves are acquires, so the later plain load of y is ordered after them"

{
 uint64_t t[2]={0,0};
 uint64_t y=0;
 0:X0=t; 0:X4=y;
 1:X0=t; 1:X4=y; uint64_t 1:X2=0; uint64_t 1:X3=0; uint64_t 1:X5=0;
}
 P0           | P1               ;
 MOV X1,#1    | LDAXP X2,X3,[X0] ;
 STR X1,[X4]  | LDR X5,[X4]      ;
 DMB SY       |                  ;
 ADD X6,X0,#8 |                  ;
 STR X1,[X6]  |                  ;

exists (1:X3=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.sy+ldaxp-arr.t
$KIT_WRAP ./MP+dmb.sy+ldaxp-arr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldaxp-arr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldp-arr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+dmb.sy+ldp-arr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldp-arr
"LDP control for MP+dmb.sy+ldxp-arr: two independent reads"

{
 uint64_t t[2]={0,0};
 0:X0=t;
 1:X0=t; uint64_t 1:X2=0; uint64_t 1:X3=0;
}
 P0           | P1             ;
 MOV X1,#1    | LDP X2,X3,[X0] ;
 ADD X5,X0,#8 |                ;
 STR X1,[X5]  |                ;
 DMB SY       |                ;
 STR X1,[X0]  |                ;

exists (1:X2=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+ldp-arr.t
$KIT_WRAP ./MP+dmb.sy+ldp-arr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldp-arr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldxp-arr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+dmb.sy+ldxp-arr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldxp-arr
"LDXP reader of two array elements written in order: herd's sca pair forbids seeing the second write without the first"

{
 uint64_t t[2]={0,0};
 0:X0=t;
 1:X0=t; uint64_t 1:X2=0; uint64_t 1:X3=0;
}
 P0           | P1              ;
 MOV X1,#1    | LDXP X2,X3,[X0] ;
 ADD X5,X0,#8 |                 ;
 STR X1,[X5]  |                 ;
 DMB SY       |                 ;
 STR X1,[X0]  |                 ;

exists (1:X2=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+ldxp-arr.t
$KIT_WRAP ./MP+dmb.sy+ldxp-arr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldxp-arr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+ldxp-i128.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+ldxp-i128.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+ldxp-i128
"A 16-byte location written by STXP and read by LDXP: single-copy atomic, no torn read"

{
 __int128 x=0;
 0:X5=x;
 1:X5=x; uint64_t 1:X2=0; uint64_t 1:X3=0;
}
 P0                 | P1              ;
 MOV X0,#1          | LDXP X2,X3,[X5] ;
 MOV X1,#2          |                 ;
 LDXP X6,X7,[X5]    |                 ;
 STXP W8,X0,X1,[X5] |                 ;

exists (1:X2=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+ldxp-i128.t
$KIT_WRAP ./MP+ldxp-i128.exe -q $LITMUSOPTS || echo "KIT: MP+ldxp-i128.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stlxp+ldaxp-i128.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+stlxp+ldaxp-i128.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stlxp+ldaxp-i128
"Release STLXP and acquire LDAXP on a 16-byte flag order the data accesses around them"

{
 __int128 f=0;
 uint64_t y=0;
 0:X5=f; 0:X1=y;
 1:X5=f; 1:X1=y; uint64_t 1:X2=0; uint64_t 1:X3=0; uint64_t 1:X4=0;
}
 P0                  | P1               ;
 MOV X0,#1           | LDAXP X2,X3,[X5] ;
 STR X0,[X1]         | LDR X4,[X1]      ;
 MOV X2,#1           |                  ;
 MOV X3,#1           |                  ;
 LDXP X6,X7,[X5]     |                  ;
 STLXP W8,X2,X3,[X5] |                  ;

exists (1:X2=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+stlxp+ldaxp-i128.t
$KIT_WRAP ./MP+stlxp+ldaxp-i128.exe -q $LITMUSOPTS || echo "KIT: MP+stlxp+ldaxp-i128.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stlxp-arr+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+stlxp-arr+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stlxp-arr+dmb.sy
"STLXP of two array elements: both halves are releases, so the earlier store to y is ordered before the high half"

{
 uint64_t t[2]={0,0};
 uint64_t y=0;
 0:X0=t; 0:X4=y;
 1:X0=t; 1:X4=y; uint64_t 1:X3=0; uint64_t 1:X5=0;
}
 P0                  | P1           ;
 MOV X1,#1           | ADD X6,X0,#8 ;
 STR X1,[X4]         | LDR X3,[X6]  ;
 LDXP X8,X9,[X0]     | DMB SY       ;
 STLXP W7,X1,X1,[X0] | LDR X5,[X4]  ;

exists (1:X3=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+stlxp-arr+dmb.sy.t
$KIT_WRAP ./MP+stlxp-arr+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+stlxp-arr+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stxp+ldxp-i128.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MP+stxp+ldxp-i128.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stxp+ldxp-i128
"Control for MP+stlxp+ldaxp-i128: without release/acquire the data access is unordered"

{
 __int128 f=0;
 uint64_t y=0;
 0:X5=f; 0:X1=y;
 1:X5=f; 1:X1=y; uint64_t 1:X2=0; uint64_t 1:X3=0; uint64_t 1:X4=0;
}
 P0                 | P1              ;
 MOV X0,#1          | LDXP X2,X3,[X5] ;
 STR X0,[X1]        | LDR X4,[X1]     ;
 MOV X2,#1          |                 ;
 MOV X3,#1          |                 ;
 LDXP X6,X7,[X5]    |                 ;
 STXP W8,X2,X3,[X5] |                 ;

exists (1:X2=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+stxp+ldxp-i128.t
$KIT_WRAP ./MP+stxp+ldxp-i128.exe -q $LITMUSOPTS || echo "KIT: MP+stxp+ldxp-i128.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPpa+dmb.stppa+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MPpa+dmb.stppa+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPpa+dmb.stppa+dmb.ld

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X2] ;
 STR W0,[X1]    | DMB LD      ;
 DMB ST         | LDR W3,[X1] ;
 MOV W3,#2      |             ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPpa+dmb.stppa+dmb.ld.t
$KIT_WRAP ./MPpa+dmb.stppa+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MPpa+dmb.stppa+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPpa+dmb.stppa+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MPpa+dmb.stppa+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPpa+dmb.stppa+dmb.sy

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X2] ;
 STR W0,[X1]    | DMB SY      ;
 DMB ST         | LDR W3,[X1] ;
 MOV W3,#2      |             ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPpa+dmb.stppa+dmb.sy.t
$KIT_WRAP ./MPpa+dmb.stppa+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MPpa+dmb.stppa+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPpa+dmb.stppa+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MPpa+dmb.stppa+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPpa+dmb.stppa+po

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X2] ;
 STR W0,[X1]    | LDR W3,[X1] ;
 DMB ST         |             ;
 MOV W3,#2      |             ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPpa+dmb.stppa+po.t
$KIT_WRAP ./MPpa+dmb.stppa+po.exe -q $LITMUSOPTS || echo "KIT: MPpa+dmb.stppa+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPpa+dmb.syppa+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MPpa+dmb.syppa+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPpa+dmb.syppa+dmb.ld

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X2] ;
 STR W0,[X1]    | DMB LD      ;
 DMB SY         | LDR W3,[X1] ;
 MOV W3,#2      |             ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPpa+dmb.syppa+dmb.ld.t
$KIT_WRAP ./MPpa+dmb.syppa+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MPpa+dmb.syppa+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPpa+dmb.syppa+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MPpa+dmb.syppa+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPpa+dmb.syppa+dmb.sy

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X2] ;
 STR W0,[X1]    | DMB SY      ;
 DMB SY         | LDR W3,[X1] ;
 MOV W3,#2      |             ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPpa+dmb.syppa+dmb.sy.t
$KIT_WRAP ./MPpa+dmb.syppa+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MPpa+dmb.syppa+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPpa+dmb.syppa+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MPpa+dmb.syppa+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPpa+dmb.syppa+po

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X2] ;
 STR W0,[X1]    | LDR W3,[X1] ;
 DMB SY         |             ;
 MOV W3,#2      |             ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPpa+dmb.syppa+po.t
$KIT_WRAP ./MPpa+dmb.syppa+po.exe -q $LITMUSOPTS || echo "KIT: MPpa+dmb.syppa+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPpa+poppa+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MPpa+poppa+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPpa+poppa+dmb.ld

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X2] ;
 STR W0,[X1]    | DMB LD      ;
 MOV W3,#2      | LDR W3,[X1] ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPpa+poppa+dmb.ld.t
$KIT_WRAP ./MPpa+poppa+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MPpa+poppa+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPpa+poppa+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MPpa+poppa+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPpa+poppa+dmb.sy

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X2] ;
 STR W0,[X1]    | DMB SY      ;
 MOV W3,#2      | LDR W3,[X1] ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPpa+poppa+dmb.sy.t
$KIT_WRAP ./MPpa+poppa+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MPpa+poppa+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPpa+poppa+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MPpa+poppa+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPpa+poppa+po

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X2] ;
 STR W0,[X1]    | LDR W3,[X1] ;
 MOV W3,#2      |             ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPpa+poppa+po.t
$KIT_WRAP ./MPpa+poppa+po.exe -q $LITMUSOPTS || echo "KIT: MPpa+poppa+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPpb+dmb.sy+dmb.ldppa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MPpb+dmb.sy+dmb.ldppa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPpb+dmb.sy+dmb.ldppa

{
 int x[2]={0,0};
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1             ;
 MOV W0,#1   | LDR W0,[X3]    ;
 STR W0,[X1] | DMB LD         ;
 DMB SY      | LDP W2,W4,[X1] ;
 MOV W2,#1   |                ;
 STR W2,[X3] |                ;

exists (1:X0=1 /\ 1:X2=0 /\ 1:X4=0)
Generated assembler
EOF
cat MPpb+dmb.sy+dmb.ldppa.t
$KIT_WRAP ./MPpb+dmb.sy+dmb.ldppa.exe -q $LITMUSOPTS || echo "KIT: MPpb+dmb.sy+dmb.ldppa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPpb+dmb.sy+dmb.syppa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MPpb+dmb.sy+dmb.syppa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPpb+dmb.sy+dmb.syppa

{
 int x[2]={0,0};
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1             ;
 MOV W0,#1   | LDR W0,[X3]    ;
 STR W0,[X1] | DMB SY         ;
 DMB SY      | LDP W2,W4,[X1] ;
 MOV W2,#1   |                ;
 STR W2,[X3] |                ;

exists (1:X0=1 /\ 1:X2=0 /\ 1:X4=0)
Generated assembler
EOF
cat MPpb+dmb.sy+dmb.syppa.t
$KIT_WRAP ./MPpb+dmb.sy+dmb.syppa.exe -q $LITMUSOPTS || echo "KIT: MPpb+dmb.sy+dmb.syppa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPpb+dmb.sy+poppa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/MPpb+dmb.sy+poppa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPpb+dmb.sy+poppa

{
 int x[2]={0,0};
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1             ;
 MOV W0,#1   | LDR W0,[X3]    ;
 STR W0,[X1] | LDP W2,W4,[X1] ;
 DMB SY      |                ;
 MOV W2,#1   |                ;
 STR W2,[X3] |                ;

exists (1:X0=1 /\ 1:X2=0 /\ 1:X4=0)
Generated assembler
EOF
cat MPpb+dmb.sy+poppa.t
$KIT_WRAP ./MPpb+dmb.sy+poppa.exe -q $LITMUSOPTS || echo "KIT: MPpb+dmb.sy+poppa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Rpa+dmb.syppa+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/Rpa+dmb.syppa+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Rpa+dmb.syppa+dmb.sy

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#1      | MOV W0,#3   ;
 STR W0,[X1]    | STR W0,[X2] ;
 DMB SY         | DMB SY      ;
 MOV W3,#2      | LDR W3,[X1] ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists (y={3,2} /\ 1:X3=0)
Generated assembler
EOF
cat Rpa+dmb.syppa+dmb.sy.t
$KIT_WRAP ./Rpa+dmb.syppa+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: Rpa+dmb.syppa+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Rpa+poppa+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/Rpa+poppa+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Rpa+poppa+dmb.sy

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#1      | MOV W0,#3   ;
 STR W0,[X1]    | STR W0,[X2] ;
 MOV W3,#2      | DMB SY      ;
 SUB W4,W3,#1   | LDR W3,[X1] ;
 STP W4,W3,[X2] |             ;

exists (y={3,2} /\ 1:X3=0)
Generated assembler
EOF
cat Rpa+poppa+dmb.sy.t
$KIT_WRAP ./Rpa+poppa+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: Rpa+poppa+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SBpa+dmb.sy+dmb.syppa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/SBpa+dmb.sy+dmb.syppa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SBpa+dmb.sy+dmb.syppa

{
 int x[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | STR W0,[X2]    ;
 DMB SY      | DMB SY         ;
 LDR W3,[X2] | LDP W3,W4,[X1] ;

exists (0:X3=0 /\ 1:X3=0 /\ 1:X4=0)
Generated assembler
EOF
cat SBpa+dmb.sy+dmb.syppa.t
$KIT_WRAP ./SBpa+dmb.sy+dmb.syppa.exe -q $LITMUSOPTS || echo "KIT: SBpa+dmb.sy+dmb.syppa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SBpa+dmb.sy+poppa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/SBpa+dmb.sy+poppa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SBpa+dmb.sy+poppa

{
 int x[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | STR W0,[X2]    ;
 DMB SY      | LDP W3,W4,[X1] ;
 LDR W3,[X2] |                ;

exists (0:X3=0 /\ 1:X3=0 /\ 1:X4=0)
Generated assembler
EOF
cat SBpa+dmb.sy+poppa.t
$KIT_WRAP ./SBpa+dmb.sy+poppa.exe -q $LITMUSOPTS || echo "KIT: SBpa+dmb.sy+poppa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f STXP-arr-2thr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/STXP-arr-2thr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 STXP-arr-2thr
"L031 shape on an array: herd forbids a pair seeing half of the other's pair"

{
 uint64_t t[2]={0,0};
 0:X2=t; uint64_t 0:X3=0; uint64_t 0:X4=0;
 1:X2=t; uint64_t 1:X3=0; uint64_t 1:X4=0;
}
 P0                 | P1                 ;
 MOV X0,#1          | MOV X0,#3          ;
 MOV X1,#2          | MOV X1,#4          ;
 LDXP X3,X4,[X2]    | LDXP X3,X4,[X2]    ;
 STXP W9,X0,X1,[X2] | STXP W9,X0,X1,[X2] ;

exists (1:X3=1 /\ 1:X4=0)
Generated assembler
EOF
cat STXP-arr-2thr.t
$KIT_WRAP ./STXP-arr-2thr.exe -q $LITMUSOPTS || echo "KIT: STXP-arr-2thr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Spa+dmb.syppa+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/Spa+dmb.syppa+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Spa+dmb.syppa+dmb.sy

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#2      | LDR W0,[X2] ;
 STR W0,[X1]    | DMB SY      ;
 DMB SY         | MOV W3,#1   ;
 MOV W3,#2      | STR W3,[X1] ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat Spa+dmb.syppa+dmb.sy.t
$KIT_WRAP ./Spa+dmb.syppa+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: Spa+dmb.syppa+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Spa+dmb.syppa+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/Spa+dmb.syppa+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Spa+dmb.syppa+po

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#2      | LDR W0,[X2] ;
 STR W0,[X1]    | MOV W3,#1   ;
 DMB SY         | STR W3,[X1] ;
 MOV W3,#2      |             ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat Spa+dmb.syppa+po.t
$KIT_WRAP ./Spa+dmb.syppa+po.exe -q $LITMUSOPTS || echo "KIT: Spa+dmb.syppa+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Spa+poppa+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/Spa+poppa+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Spa+poppa+dmb.sy

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#2      | LDR W0,[X2] ;
 STR W0,[X1]    | DMB SY      ;
 MOV W3,#2      | MOV W3,#1   ;
 SUB W4,W3,#1   | STR W3,[X1] ;
 STP W4,W3,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat Spa+poppa+dmb.sy.t
$KIT_WRAP ./Spa+poppa+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: Spa+poppa+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Spa+poppa+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/Spa+poppa+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Spa+poppa+po

{
 int y[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#2      | LDR W0,[X2] ;
 STR W0,[X1]    | MOV W3,#1   ;
 MOV W3,#2      | STR W3,[X1] ;
 SUB W4,W3,#1   |             ;
 STP W4,W3,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat Spa+poppa+po.t
$KIT_WRAP ./Spa+poppa+po.exe -q $LITMUSOPTS || echo "KIT: Spa+poppa+po.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/corpus_aarch64-pairs corpus/aarch64-pairs/2+2Wpa+dmb.sy+dmb.syppa.litmus corpus/aarch64-pairs/2+2Wpa+dmb.sy+poppa.litmus corpus/aarch64-pairs/CAS-fail-wb-co.litmus corpus/aarch64-pairs/CAS-fail-wb-coWW.litmus corpus/aarch64-pairs/CAS-fail-wb-dep.litmus corpus/aarch64-pairs/CAS-fail-wb-mp.litmus corpus/aarch64-pairs/CASL-fail-wb-rel.litmus corpus/aarch64-pairs/CASP-fail-W.litmus corpus/aarch64-pairs/CASP-fail-wb-co.litmus corpus/aarch64-pairs/CASP-i128.litmus corpus/aarch64-pairs/CASPAL-SB.litmus corpus/aarch64-pairs/LB+addr-stxr.litmus corpus/aarch64-pairs/LB+data-cas.litmus corpus/aarch64-pairs/LB+data-casp.litmus corpus/aarch64-pairs/LB+data-stlxr.litmus corpus/aarch64-pairs/LB+data-stp-arr.litmus corpus/aarch64-pairs/LB+data-swp.litmus corpus/aarch64-pairs/LB+fdata-stp-arr.litmus corpus/aarch64-pairs/LB+fdata-str.litmus corpus/aarch64-pairs/LB+fdata-stxp-arr.litmus corpus/aarch64-pairs/LB+fdata-stxp-i128.litmus corpus/aarch64-pairs/LB+fdata-stxr.litmus corpus/aarch64-pairs/LB+po-stxp-i128.litmus corpus/aarch64-pairs/LBpa+dmb.sy+dmb.syppa.litmus corpus/aarch64-pairs/LBpa+dmb.sy+poppa.litmus corpus/aarch64-pairs/LBpa+dmb.syppa+po.litmus corpus/aarch64-pairs/LBpa+po+poppa.litmus corpus/aarch64-pairs/LDAXP-STLXP-i128-MP.litmus corpus/aarch64-pairs/LDXP-STXP-i128-2thr.litmus corpus/aarch64-pairs/LDXP-W-i64.litmus corpus/aarch64-pairs/MIX-i128-ldxp-str.litmus corpus/aarch64-pairs/MIX-i128-stxp-ldr.litmus corpus/aarch64-pairs/MP+casp+dmb.sy-wr01.litmus corpus/aarch64-pairs/MP+casp+dmb.sy-wr10.litmus corpus/aarch64-pairs/MP+caspa+dmb.sy-wr01.litmus corpus/aarch64-pairs/MP+caspa+dmb.sy-wr10.litmus corpus/aarch64-pairs/MP+caspal+dmb.sy-wr01.litmus corpus/aarch64-pairs/MP+caspal+dmb.sy-wr10.litmus corpus/aarch64-pairs/MP+caspl+dmb.sy-wr01.litmus corpus/aarch64-pairs/MP+caspl+dmb.sy-wr10.litmus corpus/aarch64-pairs/MP+dmb.sy+casp-rd01.litmus corpus/aarch64-pairs/MP+dmb.sy+casp-rd10.litmus corpus/aarch64-pairs/MP+dmb.sy+caspa-rd01.litmus corpus/aarch64-pairs/MP+dmb.sy+caspa-rd10.litmus corpus/aarch64-pairs/MP+dmb.sy+caspal-rd01.litmus corpus/aarch64-pairs/MP+dmb.sy+caspal-rd10.litmus corpus/aarch64-pairs/MP+dmb.sy+caspl-rd01.litmus corpus/aarch64-pairs/MP+dmb.sy+caspl-rd10.litmus corpus/aarch64-pairs/MP+dmb.sy+ldaxp-arr.litmus corpus/aarch64-pairs/MP+dmb.sy+ldp-arr.litmus corpus/aarch64-pairs/MP+dmb.sy+ldxp-arr.litmus corpus/aarch64-pairs/MP+ldxp-i128.litmus corpus/aarch64-pairs/MP+stlxp+ldaxp-i128.litmus corpus/aarch64-pairs/MP+stlxp-arr+dmb.sy.litmus corpus/aarch64-pairs/MP+stxp+ldxp-i128.litmus corpus/aarch64-pairs/MPpa+dmb.stppa+dmb.ld.litmus corpus/aarch64-pairs/MPpa+dmb.stppa+dmb.sy.litmus corpus/aarch64-pairs/MPpa+dmb.stppa+po.litmus corpus/aarch64-pairs/MPpa+dmb.syppa+dmb.ld.litmus corpus/aarch64-pairs/MPpa+dmb.syppa+dmb.sy.litmus corpus/aarch64-pairs/MPpa+dmb.syppa+po.litmus corpus/aarch64-pairs/MPpa+poppa+dmb.ld.litmus corpus/aarch64-pairs/MPpa+poppa+dmb.sy.litmus corpus/aarch64-pairs/MPpa+poppa+po.litmus corpus/aarch64-pairs/MPpb+dmb.sy+dmb.ldppa.litmus corpus/aarch64-pairs/MPpb+dmb.sy+dmb.syppa.litmus corpus/aarch64-pairs/MPpb+dmb.sy+poppa.litmus corpus/aarch64-pairs/Rpa+dmb.syppa+dmb.sy.litmus corpus/aarch64-pairs/Rpa+poppa+dmb.sy.litmus corpus/aarch64-pairs/SBpa+dmb.sy+dmb.syppa.litmus corpus/aarch64-pairs/SBpa+dmb.sy+poppa.litmus corpus/aarch64-pairs/STXP-arr-2thr.litmus corpus/aarch64-pairs/Spa+dmb.syppa+dmb.sy.litmus corpus/aarch64-pairs/Spa+dmb.syppa+po.litmus corpus/aarch64-pairs/Spa+poppa+dmb.sy.litmus corpus/aarch64-pairs/Spa+poppa+po.litmus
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
