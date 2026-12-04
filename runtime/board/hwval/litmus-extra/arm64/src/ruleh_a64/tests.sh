#!/bin/sh
# litmus7-style driver: ./tests.sh [options for every test]
LITMUSOPTS="${@:-$LITMUSOPTS}"
date
# CPU flags a test needs (a test is skipped, and says so, if one is absent)
kit_flags=" $(awk -F: '/^flags/ {print $2; exit}' /proc/cpuinfo) "
kit_has() { case "$kit_flags" in *" $1 "*) return 0;; *) return 1;; esac; }

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-CASAL8o12+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-CASAL8o12+2W
"two 8-byte CASAL 0 -> value at byte 12 of a line (crosses a 16-byte block inside a line); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X3=0; 0:X1=0x1111111111111111; 1:X3=0; 1:X1=0x2222222222222222;
}
P0               | P1               ;
ADD X5,X4,#12    | ADD X5,X4,#12    ;
CASAL X3,X1,[X5] | CASAL X3,X1,[X5] ;
exists (not ((0:X3=0 /\ 1:X3=0x1111111111111111) \/ (0:X3=0x2222222222222222 /\ 1:X3=0)))
EOF
$KIT_WRAP ./H-a64-CASAL8o12+2W.exe -q $LITMUSOPTS || echo "KIT: H-a64-CASAL8o12+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-CASAL8o12+casal+ldr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-CASAL8o12+casal+ldr
"8-byte CASAL 0 -> all ones and plain LDR at byte 12 of a line (crosses a 16-byte block inside a line); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X0=0; 0:X1=0xffffffffffffffff;
}
P0               | P1            ;
ADD X5,X4,#12    | ADD X5,X4,#12 ;
CASAL X0,X1,[X5] | LDR X2,[X5]   ;
exists (not (1:X2=0 \/ 1:X2=0xffffffffffffffff))
EOF
$KIT_WRAP ./H-a64-CASAL8o12+casal+ldr.exe -q $LITMUSOPTS || echo "KIT: H-a64-CASAL8o12+casal+ldr.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-CASAL8o4+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-CASAL8o4+2W
"two 8-byte CASAL 0 -> value at byte 4 of a line (inside a 16-byte block); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X3=0; 0:X1=0x1111111111111111; 1:X3=0; 1:X1=0x2222222222222222;
}
P0               | P1               ;
ADD X5,X4,#4     | ADD X5,X4,#4     ;
CASAL X3,X1,[X5] | CASAL X3,X1,[X5] ;
exists (not ((0:X3=0 /\ 1:X3=0x1111111111111111) \/ (0:X3=0x2222222222222222 /\ 1:X3=0)))
EOF
$KIT_WRAP ./H-a64-CASAL8o4+2W.exe -q $LITMUSOPTS || echo "KIT: H-a64-CASAL8o4+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-CASAL8o4+casal+ldr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-CASAL8o4+casal+ldr
"8-byte CASAL 0 -> all ones and plain LDR at byte 4 of a line (inside a 16-byte block); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X0=0; 0:X1=0xffffffffffffffff;
}
P0               | P1           ;
ADD X5,X4,#4     | ADD X5,X4,#4 ;
CASAL X0,X1,[X5] | LDR X2,[X5]  ;
exists (not (1:X2=0 \/ 1:X2=0xffffffffffffffff))
EOF
$KIT_WRAP ./H-a64-CASAL8o4+casal+ldr.exe -q $LITMUSOPTS || echo "KIT: H-a64-CASAL8o4+casal+ldr.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-CASP16o8+casp+ldr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-CASP16o8+casp+ldr
"CASP of X registers (16 bytes) 0,0 -> all ones at byte 8 of a line (8- but not 16-aligned) and an 8-byte LDR of its first half; the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X0=0; 0:X1=0; 0:X2=0xffffffffffffffff; 0:X3=0xffffffffffffffff;
}
P0                    | P1           ;
ADD X5,X4,#8          | ADD X5,X4,#8 ;
CASP X0,X1,X2,X3,[X5] | LDR X6,[X5]  ;
exists (not (1:X6=0 \/ 1:X6=0xffffffffffffffff))
EOF
$KIT_WRAP ./H-a64-CASP16o8+casp+ldr.exe -q $LITMUSOPTS || echo "KIT: H-a64-CASP16o8+casp+ldr.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-CASPW4+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-CASPW4+2W
"two CASPs of W registers 0,0 -> value,value at byte 4 of a line (inside a 16-byte block, not 8-aligned); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X0=0; 0:X1=0; 0:X2=0x11111111; 0:X3=0x11111111; 1:X0=0; 1:X1=0; 1:X2=0x22222222; 1:X3=0x22222222;
}
P0                    | P1                    ;
ADD X5,X4,#4          | ADD X5,X4,#4          ;
CASP W0,W1,W2,W3,[X5] | CASP W0,W1,W2,W3,[X5] ;
exists (not ((0:X0=0 /\ 0:X1=0 /\ 1:X0=0x11111111 /\ 1:X1=0x11111111) \/ (0:X0=0x22222222 /\ 0:X1=0x22222222 /\ 1:X0=0 /\ 1:X1=0)))
EOF
$KIT_WRAP ./H-a64-CASPW4+2W.exe -q $LITMUSOPTS || echo "KIT: H-a64-CASPW4+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-LDADD8o4+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-LDADD8o4+2W
"two 8-byte LDADDALs of distinct values at byte 4 of a line (inside a 16-byte block), each read back with LDR; one event each: one add reads 0 and the other the first value, and the value after both is their sum; the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0x1111111111111111; 1:X1=0x2222222222222222;
}
P0                | P1                ;
ADD X5,X4,#4      | ADD X5,X4,#4      ;
LDADDAL X1,X3,[X5] | LDADDAL X1,X3,[X5] ;
LDR X2,[X5]       | LDR X2,[X5]       ;
exists (not ((0:X3=0 /\ 1:X3=0x1111111111111111 /\ (0:X2=0x1111111111111111 \/ 0:X2=0x3333333333333333) /\ 1:X2=0x3333333333333333) \/ (1:X3=0 /\ 0:X3=0x2222222222222222 /\ (1:X2=0x2222222222222222 \/ 1:X2=0x3333333333333333) /\ 0:X2=0x3333333333333333)))
EOF
$KIT_WRAP ./H-a64-LDADD8o4+2W.exe -q $LITMUSOPTS || echo "KIT: H-a64-LDADD8o4+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-LDAPR8o4+stlr+ldapr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-LDAPR8o4+stlr+ldapr
"8-byte STLR and LDAPR at byte 4 of a line (inside a 16-byte block); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0xffffffffffffffff;
}
P0           | P1            ;
ADD X5,X4,#4 | ADD X5,X4,#4  ;
STLR X1,[X5] | LDAPR X2,[X5] ;
exists (not (1:X2=0 \/ 1:X2=0xffffffffffffffff))
EOF
$KIT_WRAP ./H-a64-LDAPR8o4+stlr+ldapr.exe -q $LITMUSOPTS || echo "KIT: H-a64-LDAPR8o4+stlr+ldapr.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-LDAR8o12+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-LDAR8o12+2W
"two 8-byte STLRs at byte 12 of a line (crosses a 16-byte block inside a line), each read back with LDAR; the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0x1111111111111111; 1:X1=0x2222222222222222;
}
P0            | P1            ;
ADD X5,X4,#12 | ADD X5,X4,#12 ;
STLR X1,[X5]  | STLR X1,[X5]  ;
LDAR X2,[X5]  | LDAR X2,[X5]  ;
exists (not ((0:X2=0x1111111111111111 \/ 0:X2=0x2222222222222222) /\ (1:X2=0x1111111111111111 \/ 1:X2=0x2222222222222222)))
EOF
$KIT_WRAP ./H-a64-LDAR8o12+2W.exe -q $LITMUSOPTS || echo "KIT: H-a64-LDAR8o12+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-LDAR8o12+stlr+ldar.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-LDAR8o12+stlr+ldar
"8-byte STLR and LDAR at byte 12 of a line (crosses a 16-byte block inside a line); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0xffffffffffffffff;
}
P0            | P1            ;
ADD X5,X4,#12 | ADD X5,X4,#12 ;
STLR X1,[X5]  | LDAR X2,[X5]  ;
exists (not (1:X2=0 \/ 1:X2=0xffffffffffffffff))
EOF
$KIT_WRAP ./H-a64-LDAR8o12+stlr+ldar.exe -q $LITMUSOPTS || echo "KIT: H-a64-LDAR8o12+stlr+ldar.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-LDAR8o4+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-LDAR8o4+2W
"two 8-byte STLRs at byte 4 of a line (inside a 16-byte block), each read back with LDAR; the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0x1111111111111111; 1:X1=0x2222222222222222;
}
P0           | P1           ;
ADD X5,X4,#4 | ADD X5,X4,#4 ;
STLR X1,[X5] | STLR X1,[X5] ;
LDAR X2,[X5] | LDAR X2,[X5] ;
exists (not ((0:X2=0x1111111111111111 \/ 0:X2=0x2222222222222222) /\ (1:X2=0x1111111111111111 \/ 1:X2=0x2222222222222222)))
EOF
$KIT_WRAP ./H-a64-LDAR8o4+2W.exe -q $LITMUSOPTS || echo "KIT: H-a64-LDAR8o4+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-LDAR8o4+stlr+ldar.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-LDAR8o4+stlr+ldar
"8-byte STLR and LDAR at byte 4 of a line (inside a 16-byte block); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0xffffffffffffffff;
}
P0           | P1           ;
ADD X5,X4,#4 | ADD X5,X4,#4 ;
STLR X1,[X5] | LDAR X2,[X5] ;
exists (not (1:X2=0 \/ 1:X2=0xffffffffffffffff))
EOF
$KIT_WRAP ./H-a64-LDAR8o4+stlr+ldar.exe -q $LITMUSOPTS || echo "KIT: H-a64-LDAR8o4+stlr+ldar.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-LDXR8o4+loop.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-LDXR8o4+loop
"two LDXR/STXR swap loops, 8 bytes at byte 4 of a line (inside a 16-byte block); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0x1111111111111111; 1:X1=0x2222222222222222;
}
P0              | P1              ;
ADD X5,X4,#4    | ADD X5,X4,#4    ;
LC00:           | LC01:           ;
LDXR X3,[X5]    | LDXR X3,[X5]    ;
STXR W6,X1,[X5] | STXR W6,X1,[X5] ;
CBNZ W6,LC00    | CBNZ W6,LC01    ;
exists (not ((0:X3=0 /\ 1:X3=0x1111111111111111) \/ (0:X3=0x2222222222222222 /\ 1:X3=0)))
EOF
$KIT_WRAP ./H-a64-LDXR8o4+loop.exe -q $LITMUSOPTS || echo "KIT: H-a64-LDXR8o4+loop.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-LDXR8o4+str+ldxr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-LDXR8o4+str+ldxr
"plain 8-byte STR and LDXR at byte 4 of a line (inside a 16-byte block; an exclusive); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0xffffffffffffffff;
}
P0           | P1           ;
ADD X5,X4,#4 | ADD X5,X4,#4 ;
STR X1,[X5]  | LDXR X2,[X5] ;
exists (not (1:X2=0 \/ 1:X2=0xffffffffffffffff))
EOF
$KIT_WRAP ./H-a64-LDXR8o4+str+ldxr.exe -q $LITMUSOPTS || echo "KIT: H-a64-LDXR8o4+str+ldxr.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-STLR4o2+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-STLR4o2+2W
"two 4-byte STLRs at byte 2 of a line (inside a 16-byte block, not 4-aligned), each read back with LDAR; the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0x11111111; 1:X1=0x22222222;
}
P0           | P1           ;
ADD X5,X4,#2 | ADD X5,X4,#2 ;
STLR W1,[X5] | STLR W1,[X5] ;
LDAR W2,[X5] | LDAR W2,[X5] ;
exists (not ((0:X2=0x11111111 \/ 0:X2=0x22222222) /\ (1:X2=0x11111111 \/ 1:X2=0x22222222)))
EOF
$KIT_WRAP ./H-a64-STLR4o2+2W.exe -q $LITMUSOPTS || echo "KIT: H-a64-STLR4o2+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-SWP8o4+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-SWP8o4+2W
"two 8-byte SWPs at byte 4 of a line (inside a 16-byte block); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0x1111111111111111; 1:X1=0x2222222222222222;
}
P0             | P1             ;
ADD X5,X4,#4   | ADD X5,X4,#4   ;
SWP X1,X3,[X5] | SWP X1,X3,[X5] ;
exists (not ((0:X3=0 /\ 1:X3=0x1111111111111111) \/ (0:X3=0x2222222222222222 /\ 1:X3=0)))
EOF
$KIT_WRAP ./H-a64-SWP8o4+2W.exe -q $LITMUSOPTS || echo "KIT: H-a64-SWP8o4+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-SWP8o4+swp+ldr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-SWP8o4+swp+ldr
"8-byte SWP of all ones and plain LDR at byte 4 of a line (inside a 16-byte block); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0xffffffffffffffff;
}
P0             | P1           ;
ADD X5,X4,#4   | ADD X5,X4,#4 ;
SWP X1,X3,[X5] | LDR X2,[X5]  ;
exists (not (1:X2=0 \/ 1:X2=0xffffffffffffffff))
EOF
$KIT_WRAP ./H-a64-SWP8o4+swp+ldr.exe -q $LITMUSOPTS || echo "KIT: H-a64-SWP8o4+swp+ldr.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-U8o12+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-U8o12+2W
"two plain 8-byte STRs at byte 12 of a line (crosses a 16-byte block inside a line), each read back; the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0x1111111111111111; 1:X1=0x2222222222222222;
}
P0            | P1            ;
ADD X5,X4,#12 | ADD X5,X4,#12 ;
STR X1,[X5]   | STR X1,[X5]   ;
LDR X2,[X5]   | LDR X2,[X5]   ;
exists (not ((0:X2=0x1111111111111111 \/ 0:X2=0x2222222222222222) /\ (1:X2=0x1111111111111111 \/ 1:X2=0x2222222222222222)))
EOF
$KIT_WRAP ./H-a64-U8o12+2W.exe -q $LITMUSOPTS || echo "KIT: H-a64-U8o12+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-a64/H-a64-U8o12+str+ldr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 H-a64-U8o12+str+ldr
"plain 8-byte STR and LDR at byte 12 of a line (crosses a 16-byte block inside a line); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:X4=x; 1:X4=x; 0:X1=0xffffffffffffffff;
}
P0            | P1            ;
ADD X5,X4,#12 | ADD X5,X4,#12 ;
STR X1,[X5]   | LDR X2,[X5]   ;
exists (not (1:X2=0 \/ 1:X2=0xffffffffffffffff))
EOF
$KIT_WRAP ./H-a64-U8o12+str+ldr.exe -q $LITMUSOPTS || echo "KIT: H-a64-U8o12+str+ldr.exe exit status $?"
date
