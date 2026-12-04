#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f CAS+caspal-arr+casal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/CAS+caspal-arr+casal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CAS+caspal-arr+casal
"CASPAL (0,0)->(1,2) on t[0..1] vs CASAL 0->3 on t[0]: exactly one succeeds; CASP reads both halves at once"

{
 uint64_t t[2]={0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t; uint64_t 1:X5=0;
}
 P0                      | P1               ;
 MOV X0,#0               | MOV X5,#0        ;
 MOV X1,#0               | MOV X6,#3        ;
 MOV X2,#1               | CASAL X5,X6,[X4] ;
 MOV X3,#2               |                  ;
 CASPAL X0,X1,X2,X3,[X4] |                  ;

locations [t;]
exists (0:X0=0 /\ 1:X5=0)
Generated assembler
EOF
cat CAS+caspal-arr+casal.t
$KIT_WRAP ./CAS+caspal-arr+casal.exe -q $LITMUSOPTS || echo "KIT: CAS+caspal-arr+casal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoWW+stp+caspal-i128.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/CoWW+stp+caspal-i128.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoWW+stp+caspal-i128
"STP (1,1) vs CASPAL (0,0)->(2,2) on one 16-byte location: CASP reads a whole value; the STP is last either way"

{
 __int128 x=0;
 0:X4=x;
 1:X4=x; uint64_t 1:X0=0; uint64_t 1:X1=0;
}
 P0             | P1                      ;
 MOV X0,#1      | MOV X0,#0               ;
 MOV X1,#1      | MOV X1,#0               ;
 STP X0,X1,[X4] | MOV X2,#2               ;
                | MOV X3,#2               ;
                | CASPAL X0,X1,X2,X3,[X4] ;

locations [x;]
exists (1:X0=1 /\ 1:X1=0 \/ 1:X0=0 /\ 1:X1=1)
Generated assembler
EOF
cat CoWW+stp+caspal-i128.t
$KIT_WRAP ./CoWW+stp+caspal-i128.exe -q $LITMUSOPTS || echo "KIT: CoWW+stp+caspal-i128.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ldp-stp-i128.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/LB+ldp-stp-i128.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ldp-stp-i128
"FEAT_LSE2: LB with LDP of one 16-byte location then STP of the other, plain on both sides"

{
 __int128 x=0;
 __int128 y=0;
 0:X5=x; 0:X6=y; uint64_t 0:X7=0; uint64_t 0:X8=0;
 1:X5=y; 1:X6=x; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0             | P1             ;
 LDP X7,X8,[X5] | LDP X7,X8,[X5] ;
 MOV X0,#1      | MOV X0,#1      ;
 MOV X1,#1      | MOV X1,#1      ;
 STP X0,X1,[X6] | STP X0,X1,[X6] ;

exists (0:X7=1 /\ 1:X7=1 \/ 0:X7=1 /\ 0:X8=0 \/ 1:X7=1 /\ 1:X8=0)
Generated assembler
EOF
cat LB+ldp-stp-i128.t
$KIT_WRAP ./LB+ldp-stp-i128.exe -q $LITMUSOPTS || echo "KIT: LB+ldp-stp-i128.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+caspal-i128+ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+caspal-i128+ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+caspal-i128+ldp
"CASPAL (0,0)->(1,2) on a 16-byte location vs an LSE2 LDP: CASP is single-copy atomic at 128 bits (Arm ARM B2.2.1), so no torn read"

{
 __int128 x=0;
 0:X4=x; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=x; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0                      | P1             ;
 MOV X0,#0               | LDP X7,X8,[X4] ;
 MOV X1,#0               |                ;
 MOV X2,#1               |                ;
 MOV X3,#2               |                ;
 CASPAL X0,X1,X2,X3,[X4] |                ;

exists (1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+caspal-i128+ldp.t
$KIT_WRAP ./MP+caspal-i128+ldp.exe -q $LITMUSOPTS || echo "KIT: MP+caspal-i128+ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy-stp-i128+ldp-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+dmb.sy-stp-i128+ldp-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy-stp-i128+ldp-dmb.ld
"FEAT_LSE2: the lowering's release pair store (DMB SY; STP) as the flag and acquire pair load (LDP; DMB LD) as the reader; the data is a plain word"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0; uint64_t 1:X3=0;
}
 P0             | P1             ;
 MOV X0,#1      | LDP X7,X8,[X5] ;
 MOV X1,#2      | DMB LD         ;
 STR X0,[X6]    | LDR X3,[X6]    ;
 DMB SY         |                ;
 STP X0,X1,[X5] |                ;

exists (1:X7=1 /\ 1:X8=2 /\ 1:X3=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+dmb.sy-stp-i128+ldp-dmb.ld.t
$KIT_WRAP ./MP+dmb.sy-stp-i128+ldp-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy-stp-i128+ldp-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po-stp-i128+ldp-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+po-stp-i128+ldp-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po-stp-i128+ldp-dmb.ld
"FEAT_LSE2: control for the pair flag: the writer has no DMB SY, so the flag may be seen before the data, but the flag is never torn"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0; uint64_t 1:X3=0;
}
 P0             | P1             ;
 MOV X0,#1      | LDP X7,X8,[X5] ;
 MOV X1,#2      | DMB LD         ;
 STR X0,[X6]    | LDR X3,[X6]    ;
 STP X0,X1,[X5] |                ;

exists (1:X7=1 /\ 1:X8=2 /\ 1:X3=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+po-stp-i128+ldp-dmb.ld.t
$KIT_WRAP ./MP+po-stp-i128+ldp-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+po-stp-i128+ldp-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp-i128+casl+poqp-ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+stp-i128+casl+poqp-ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp-i128+casl+poqp-ldp
"FEAT_LSE2: STP then CASL flag 0->1; reader LDAPR flag then LDP. The 16-byte pair is one access; the flag orders it unless a side is plain"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0              | P1             ;
 MOV X0,#1       | LDAPR X3,[X6]  ;
 MOV X1,#2       | LDP X7,X8,[X5] ;
 STP X0,X1,[X5]  |                ;
 MOV X2,#0       |                ;
 CASL X2,X0,[X6] |                ;

exists (1:X3=1 /\ 1:X7=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+stp-i128+casl+poqp-ldp.t
$KIT_WRAP ./MP+stp-i128+casl+poqp-ldp.exe -q $LITMUSOPTS || echo "KIT: MP+stp-i128+casl+poqp-ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp-i128+dmb.st+addr-ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+stp-i128+dmb.st+addr-ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp-i128+dmb.st+addr-ldp
"FEAT_LSE2: STP, DMB ST, STR flag; reader LDR flag then address-dependent LDP. The 16-byte pair is one access; the flag orders it unless a side is plain"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0             | P1              ;
 MOV X0,#1      | LDR X3,[X6]     ;
 MOV X1,#2      | EOR X9,X3,X3    ;
 STP X0,X1,[X5] | ADD X10,X5,X9   ;
 DMB ST         | LDP X7,X8,[X10] ;
 STR X0,[X6]    |                 ;

exists (1:X3=1 /\ 1:X7=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+stp-i128+dmb.st+addr-ldp.t
$KIT_WRAP ./MP+stp-i128+dmb.st+addr-ldp.exe -q $LITMUSOPTS || echo "KIT: MP+stp-i128+dmb.st+addr-ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp-i128+dmb.st+poap-ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+stp-i128+dmb.st+poap-ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp-i128+dmb.st+poap-ldp
"FEAT_LSE2: STP, DMB ST, STR flag; reader LDAR flag then LDP. The 16-byte pair is one access; the flag orders it unless a side is plain"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0             | P1             ;
 MOV X0,#1      | LDAR X3,[X6]   ;
 MOV X1,#2      | LDP X7,X8,[X5] ;
 STP X0,X1,[X5] |                ;
 DMB ST         |                ;
 STR X0,[X6]    |                ;

exists (1:X3=1 /\ 1:X7=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+stp-i128+dmb.st+poap-ldp.t
$KIT_WRAP ./MP+stp-i128+dmb.st+poap-ldp.exe -q $LITMUSOPTS || echo "KIT: MP+stp-i128+dmb.st+poap-ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp-i128+po+po-ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+stp-i128+po+po-ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp-i128+po+po-ldp
"FEAT_LSE2: STP then STR flag (control); reader LDR flag then LDP (control). The 16-byte pair is one access; the flag orders it unless a side is plain"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0             | P1             ;
 MOV X0,#1      | LDR X3,[X6]    ;
 MOV X1,#2      | LDP X7,X8,[X5] ;
 STP X0,X1,[X5] |                ;
 STR X0,[X6]    |                ;

exists (1:X3=1 /\ 1:X7=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+stp-i128+po+po-ldp.t
$KIT_WRAP ./MP+stp-i128+po+po-ldp.exe -q $LITMUSOPTS || echo "KIT: MP+stp-i128+po+po-ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp-i128+popl+addr-ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+stp-i128+popl+addr-ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp-i128+popl+addr-ldp
"FEAT_LSE2: STP then STLR flag; reader LDR flag then address-dependent LDP. The 16-byte pair is one access; the flag orders it unless a side is plain"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0             | P1              ;
 MOV X0,#1      | LDR X3,[X6]     ;
 MOV X1,#2      | EOR X9,X3,X3    ;
 STP X0,X1,[X5] | ADD X10,X5,X9   ;
 STLR X0,[X6]   | LDP X7,X8,[X10] ;

exists (1:X3=1 /\ 1:X7=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+stp-i128+popl+addr-ldp.t
$KIT_WRAP ./MP+stp-i128+popl+addr-ldp.exe -q $LITMUSOPTS || echo "KIT: MP+stp-i128+popl+addr-ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp-i128+popl+casa-ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+stp-i128+popl+casa-ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp-i128+popl+casa-ldp
"FEAT_LSE2: STP then STLR flag; reader CASA flag 1->2 (fails on 0, still acquire) then LDP. The 16-byte pair is one access; the flag orders it unless a side is plain"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0             | P1              ;
 MOV X0,#1      | MOV X3,#1       ;
 MOV X1,#2      | MOV X4,#2       ;
 STP X0,X1,[X5] | CASA X3,X4,[X6] ;
 STLR X0,[X6]   | LDP X7,X8,[X5]  ;

exists (1:X3=1 /\ 1:X7=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+stp-i128+popl+casa-ldp.t
$KIT_WRAP ./MP+stp-i128+popl+casa-ldp.exe -q $LITMUSOPTS || echo "KIT: MP+stp-i128+popl+casa-ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp-i128+popl+po-ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+stp-i128+popl+po-ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp-i128+popl+po-ldp
"FEAT_LSE2: STP then STLR flag; reader LDR flag then LDP (control). The 16-byte pair is one access; the flag orders it unless a side is plain"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0             | P1             ;
 MOV X0,#1      | LDR X3,[X6]    ;
 MOV X1,#2      | LDP X7,X8,[X5] ;
 STP X0,X1,[X5] |                ;
 STLR X0,[X6]   |                ;

exists (1:X3=1 /\ 1:X7=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+stp-i128+popl+po-ldp.t
$KIT_WRAP ./MP+stp-i128+popl+po-ldp.exe -q $LITMUSOPTS || echo "KIT: MP+stp-i128+popl+po-ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp-i128+popl+poap-ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+stp-i128+popl+poap-ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp-i128+popl+poap-ldp
"FEAT_LSE2: STP then STLR flag; reader LDAR flag then LDP. The 16-byte pair is one access; the flag orders it unless a side is plain"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0             | P1             ;
 MOV X0,#1      | LDAR X3,[X6]   ;
 MOV X1,#2      | LDP X7,X8,[X5] ;
 STP X0,X1,[X5] |                ;
 STLR X0,[X6]   |                ;

exists (1:X3=1 /\ 1:X7=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+stp-i128+popl+poap-ldp.t
$KIT_WRAP ./MP+stp-i128+popl+poap-ldp.exe -q $LITMUSOPTS || echo "KIT: MP+stp-i128+popl+poap-ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp-i128+popl+poqp-ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+stp-i128+popl+poqp-ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp-i128+popl+poqp-ldp
"FEAT_LSE2: STP then STLR flag; reader LDAPR flag then LDP. The 16-byte pair is one access; the flag orders it unless a side is plain"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0             | P1             ;
 MOV X0,#1      | LDAPR X3,[X6]  ;
 MOV X1,#2      | LDP X7,X8,[X5] ;
 STP X0,X1,[X5] |                ;
 STLR X0,[X6]   |                ;

exists (1:X3=1 /\ 1:X7=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+stp-i128+popl+poqp-ldp.t
$KIT_WRAP ./MP+stp-i128+popl+poqp-ldp.exe -q $LITMUSOPTS || echo "KIT: MP+stp-i128+popl+poqp-ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp
"FEAT_LSE2: message passing with a 16-byte payload: STP; DMB SY; STR flag, reader LDR flag; DMB LD; LDP. No torn read, no stale payload"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0; uint64_t 1:X3=0;
}
 P0             | P1             ;
 MOV X0,#1      | LDR X3,[X6]    ;
 MOV X1,#2      | DMB LD         ;
 STP X0,X1,[X5] | LDP X7,X8,[X5] ;
 DMB SY         |                ;
 STR X0,[X6]    |                ;

exists (1:X3=1 /\ 1:X7=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.t
$KIT_WRAP ./MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.exe -q $LITMUSOPTS || echo "KIT: MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp-i128-dmb.sy+po-ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/MP+stp-i128-dmb.sy+po-ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp-i128-dmb.sy+po-ldp
"FEAT_LSE2: control for the 16-byte payload: the reader has no DMB LD, so a stale payload is allowed, but never a torn one"

{
 __int128 x=0;
 uint64_t y=0;
 0:X5=x; 0:X6=y;
 1:X5=x; 1:X6=y; uint64_t 1:X7=0; uint64_t 1:X8=0; uint64_t 1:X3=0;
}
 P0             | P1             ;
 MOV X0,#1      | LDR X3,[X6]    ;
 MOV X1,#2      | LDP X7,X8,[X5] ;
 STP X0,X1,[X5] |                ;
 DMB SY         |                ;
 STR X0,[X6]    |                ;

exists (1:X3=1 /\ 1:X7=0 \/ 1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+stp-i128-dmb.sy+po-ldp.t
$KIT_WRAP ./MP+stp-i128-dmb.sy+po-ldp.exe -q $LITMUSOPTS || echo "KIT: MP+stp-i128-dmb.sy+po-ldp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+stp-ldp-i128+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/SB+stp-ldp-i128+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+stp-ldp-i128+dmb.sys
"FEAT_LSE2: SB with STP; DMB SY; LDP of the other 16-byte location on both sides"

{
 __int128 x=0;
 __int128 y=0;
 0:X5=x; 0:X6=y; uint64_t 0:X7=0; uint64_t 0:X8=0;
 1:X5=y; 1:X6=x; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0             | P1             ;
 MOV X0,#1      | MOV X0,#1      ;
 MOV X1,#1      | MOV X1,#1      ;
 STP X0,X1,[X5] | STP X0,X1,[X5] ;
 DMB SY         | DMB SY         ;
 LDP X7,X8,[X6] | LDP X7,X8,[X6] ;

exists (0:X7=0 /\ 1:X7=0 \/ 0:X7=1 /\ 0:X8=0 \/ 1:X7=1 /\ 1:X8=0)
Generated assembler
EOF
cat SB+stp-ldp-i128+dmb.sys.t
$KIT_WRAP ./SB+stp-ldp-i128+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: SB+stp-ldp-i128+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/corpus_lowering_aarch64_lse2 corpus/lowering/aarch64/lse2/CAS+caspal-arr+casal.litmus corpus/lowering/aarch64/lse2/CoWW+stp+caspal-i128.litmus corpus/lowering/aarch64/lse2/LB+ldp-stp-i128.litmus corpus/lowering/aarch64/lse2/MP+caspal-i128+ldp.litmus corpus/lowering/aarch64/lse2/MP+dmb.sy-stp-i128+ldp-dmb.ld.litmus corpus/lowering/aarch64/lse2/MP+po-stp-i128+ldp-dmb.ld.litmus corpus/lowering/aarch64/lse2/MP+stp-i128+casl+poqp-ldp.litmus corpus/lowering/aarch64/lse2/MP+stp-i128+dmb.st+addr-ldp.litmus corpus/lowering/aarch64/lse2/MP+stp-i128+dmb.st+poap-ldp.litmus corpus/lowering/aarch64/lse2/MP+stp-i128+po+po-ldp.litmus corpus/lowering/aarch64/lse2/MP+stp-i128+popl+addr-ldp.litmus corpus/lowering/aarch64/lse2/MP+stp-i128+popl+casa-ldp.litmus corpus/lowering/aarch64/lse2/MP+stp-i128+popl+po-ldp.litmus corpus/lowering/aarch64/lse2/MP+stp-i128+popl+poap-ldp.litmus corpus/lowering/aarch64/lse2/MP+stp-i128+popl+poqp-ldp.litmus corpus/lowering/aarch64/lse2/MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.litmus corpus/lowering/aarch64/lse2/MP+stp-i128-dmb.sy+po-ldp.litmus corpus/lowering/aarch64/lse2/SB+stp-ldp-i128+dmb.sys.litmus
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
