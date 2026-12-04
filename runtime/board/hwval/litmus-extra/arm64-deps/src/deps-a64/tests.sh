#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f LB+addr-CAS.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-CAS.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-CAS

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 MOV X9,#1       | MOV X9,#1   ;
 ADD X8,X2,X7    | STR X9,[X1] ;
 CAS X10,X9,[X8] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-CAS.t
$KIT_WRAP ./LB+addr-CAS.exe -q $LITMUSOPTS || echo "KIT: LB+addr-CAS.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-CASP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-CASP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-CASP

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0; int64_t 0:X10=0; int64_t 0:X11=0; int64_t 0:X12=0; int64_t 0:X13=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                        | P1          ;
 LDR X0,[X1]               | LDR X0,[X2] ;
 EOR X7,X0,X0              | DMB SY      ;
 MOV X9,#1                 | MOV X9,#1   ;
 ADD X8,X2,X7              | STR X9,[X1] ;
 MOV X12,#1                |             ;
 CASP X10,X11,X12,X13,[X8] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-CASP.t
$KIT_WRAP ./LB+addr-CASP.exe -q $LITMUSOPTS || echo "KIT: LB+addr-CASP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-LDADD.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-LDADD.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-LDADD

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1          ;
 LDR X0,[X1]      | LDR X0,[X2] ;
 EOR X7,X0,X0     | DMB SY      ;
 MOV X9,#1        | MOV X9,#1   ;
 ADD X8,X2,X7     | STR X9,[X1] ;
 LDADD X9,X4,[X8] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-LDADD.t
$KIT_WRAP ./LB+addr-LDADD.exe -q $LITMUSOPTS || echo "KIT: LB+addr-LDADD.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-LDSET.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-LDSET.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-LDSET

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1          ;
 LDR X0,[X1]      | LDR X0,[X2] ;
 EOR X7,X0,X0     | DMB SY      ;
 MOV X9,#1        | MOV X9,#1   ;
 ADD X8,X2,X7     | STR X9,[X1] ;
 LDSET X9,X4,[X8] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-LDSET.t
$KIT_WRAP ./LB+addr-LDSET.exe -q $LITMUSOPTS || echo "KIT: LB+addr-LDSET.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STPW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STPW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STPW-base

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR W0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 MOV X9,#1       | MOV X9,#1   ;
 ADD X8,X2,X7    | STR X9,[X1] ;
 STP W9,WZR,[X8] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STPW-base.t
$KIT_WRAP ./LB+addr-STPW-base.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STPW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STPW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STPW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STPW-post

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1          ;
 LDR X0,[X1]        | LDR W0,[X2] ;
 EOR X7,X0,X0       | DMB SY      ;
 MOV X9,#1          | MOV X9,#1   ;
 ADD X8,X2,X7       | STR X9,[X1] ;
 STP W9,WZR,[X8],#0 |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STPW-post.t
$KIT_WRAP ./LB+addr-STPW-post.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STPW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STPW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STPW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STPW-pre

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                  | P1          ;
 LDR X0,[X1]         | LDR W0,[X2] ;
 EOR X7,X0,X0        | DMB SY      ;
 MOV X9,#1           | MOV X9,#1   ;
 ADD X8,X2,X7        | STR X9,[X1] ;
 STP W9,WZR,[X8,#0]! |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STPW-pre.t
$KIT_WRAP ./LB+addr-STPW-pre.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STPW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STPX-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STPX-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STPX-base

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 MOV X9,#1      | MOV X9,#1   ;
 ADD X8,X2,X7   | STR X9,[X1] ;
 STP X9,X9,[X8] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STPX-base.t
$KIT_WRAP ./LB+addr-STPX-base.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STPX-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STPX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STPX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STPX-post

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1          ;
 LDR X0,[X1]       | LDR X0,[X2] ;
 EOR X7,X0,X0      | DMB SY      ;
 MOV X9,#1         | MOV X9,#1   ;
 ADD X8,X2,X7      | STR X9,[X1] ;
 STP X9,X9,[X8],#0 |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STPX-post.t
$KIT_WRAP ./LB+addr-STPX-post.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STPX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STPX-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STPX-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STPX-pre

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1          ;
 LDR X0,[X1]        | LDR X0,[X2] ;
 EOR X7,X0,X0       | DMB SY      ;
 MOV X9,#1          | MOV X9,#1   ;
 ADD X8,X2,X7       | STR X9,[X1] ;
 STP X9,X9,[X8,#0]! |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STPX-pre.t
$KIT_WRAP ./LB+addr-STPX-pre.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STPX-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRBW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRBW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRBW-base

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0           | P1           ;
 LDR X0,[X1]  | LDRB W0,[X2] ;
 EOR X7,X0,X0 | DMB SY       ;
 MOV X9,#1    | MOV X9,#1    ;
 ADD X8,X2,X7 | STR X9,[X1]  ;
 STRB W9,[X8] |              ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRBW-base.t
$KIT_WRAP ./LB+addr-STRBW-base.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRBW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRBW-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRBW-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRBW-lsl

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1           ;
 LDR X0,[X1]     | LDRB W0,[X2] ;
 EOR X7,X0,X0    | DMB SY       ;
 MOV X9,#1       | MOV X9,#1    ;
 STRB W9,[X2,X7] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRBW-lsl.t
$KIT_WRAP ./LB+addr-STRBW-lsl.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRBW-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRBW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRBW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRBW-post

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1           ;
 LDR X0,[X1]     | LDRB W0,[X2] ;
 EOR X7,X0,X0    | DMB SY       ;
 MOV X9,#1       | MOV X9,#1    ;
 ADD X8,X2,X7    | STR X9,[X1]  ;
 STRB W9,[X8],#0 |              ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRBW-post.t
$KIT_WRAP ./LB+addr-STRBW-post.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRBW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRBW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRBW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRBW-pre

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRB W0,[X2] ;
 EOR X7,X0,X0     | DMB SY       ;
 MOV X9,#1        | MOV X9,#1    ;
 ADD X8,X2,X7     | STR X9,[X1]  ;
 STRB W9,[X8,#0]! |              ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRBW-pre.t
$KIT_WRAP ./LB+addr-STRBW-pre.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRBW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRBW-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRBW-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRBW-reg

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1           ;
 LDR X0,[X1]     | LDRB W0,[X2] ;
 EOR X7,X0,X0    | DMB SY       ;
 MOV X9,#1       | MOV X9,#1    ;
 STRB W9,[X2,X7] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRBW-reg.t
$KIT_WRAP ./LB+addr-STRBW-reg.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRBW-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRBW-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRBW-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRBW-sxtw

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                   | P1           ;
 LDR X0,[X1]          | LDRB W0,[X2] ;
 EOR X7,X0,X0         | DMB SY       ;
 MOV X9,#1            | MOV X9,#1    ;
 STRB W9,[X2,W7,SXTW] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRBW-sxtw.t
$KIT_WRAP ./LB+addr-STRBW-sxtw.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRBW-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRBW-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRBW-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRBW-uxtw

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                   | P1           ;
 LDR X0,[X1]          | LDRB W0,[X2] ;
 EOR X7,X0,X0         | DMB SY       ;
 MOV X9,#1            | MOV X9,#1    ;
 STRB W9,[X2,W7,UXTW] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRBW-uxtw.t
$KIT_WRAP ./LB+addr-STRBW-uxtw.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRBW-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRHW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRHW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRHW-base

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0           | P1           ;
 LDR X0,[X1]  | LDRH W0,[X2] ;
 EOR X7,X0,X0 | DMB SY       ;
 MOV X9,#1    | MOV X9,#1    ;
 ADD X8,X2,X7 | STR X9,[X1]  ;
 STRH W9,[X8] |              ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRHW-base.t
$KIT_WRAP ./LB+addr-STRHW-base.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRHW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRHW-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRHW-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRHW-lsl

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                     | P1           ;
 LDR X0,[X1]            | LDRH W0,[X2] ;
 EOR X7,X0,X0           | DMB SY       ;
 MOV X9,#1              | MOV X9,#1    ;
 STRH W9,[X2,X7,LSL #1] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRHW-lsl.t
$KIT_WRAP ./LB+addr-STRHW-lsl.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRHW-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRHW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRHW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRHW-post

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1           ;
 LDR X0,[X1]     | LDRH W0,[X2] ;
 EOR X7,X0,X0    | DMB SY       ;
 MOV X9,#1       | MOV X9,#1    ;
 ADD X8,X2,X7    | STR X9,[X1]  ;
 STRH W9,[X8],#0 |              ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRHW-post.t
$KIT_WRAP ./LB+addr-STRHW-post.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRHW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRHW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRHW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRHW-pre

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRH W0,[X2] ;
 EOR X7,X0,X0     | DMB SY       ;
 MOV X9,#1        | MOV X9,#1    ;
 ADD X8,X2,X7     | STR X9,[X1]  ;
 STRH W9,[X8,#0]! |              ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRHW-pre.t
$KIT_WRAP ./LB+addr-STRHW-pre.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRHW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRHW-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRHW-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRHW-reg

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1           ;
 LDR X0,[X1]     | LDRH W0,[X2] ;
 EOR X7,X0,X0    | DMB SY       ;
 MOV X9,#1       | MOV X9,#1    ;
 STRH W9,[X2,X7] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRHW-reg.t
$KIT_WRAP ./LB+addr-STRHW-reg.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRHW-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRHW-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRHW-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRHW-sxtw

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                   | P1           ;
 LDR X0,[X1]          | LDRH W0,[X2] ;
 EOR X7,X0,X0         | DMB SY       ;
 MOV X9,#1            | MOV X9,#1    ;
 STRH W9,[X2,W7,SXTW] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRHW-sxtw.t
$KIT_WRAP ./LB+addr-STRHW-sxtw.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRHW-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRHW-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRHW-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRHW-uxtw

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                   | P1           ;
 LDR X0,[X1]          | LDRH W0,[X2] ;
 EOR X7,X0,X0         | DMB SY       ;
 MOV X9,#1            | MOV X9,#1    ;
 STRH W9,[X2,W7,UXTW] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRHW-uxtw.t
$KIT_WRAP ./LB+addr-STRHW-uxtw.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRHW-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRW-base

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0           | P1          ;
 LDR X0,[X1]  | LDR W0,[X2] ;
 EOR X7,X0,X0 | DMB SY      ;
 MOV X9,#1    | MOV X9,#1   ;
 ADD X8,X2,X7 | STR X9,[X1] ;
 STR W9,[X8]  |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRW-base.t
$KIT_WRAP ./LB+addr-STRW-base.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRW-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRW-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRW-lsl

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                    | P1          ;
 LDR X0,[X1]           | LDR W0,[X2] ;
 EOR X7,X0,X0          | DMB SY      ;
 MOV X9,#1             | MOV X9,#1   ;
 STR W9,[X2,X7,LSL #2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRW-lsl.t
$KIT_WRAP ./LB+addr-STRW-lsl.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRW-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRW-post

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR W0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 MOV X9,#1      | MOV X9,#1   ;
 ADD X8,X2,X7   | STR X9,[X1] ;
 STR W9,[X8],#0 |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRW-post.t
$KIT_WRAP ./LB+addr-STRW-post.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRW-pre

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR W0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 MOV X9,#1       | MOV X9,#1   ;
 ADD X8,X2,X7    | STR X9,[X1] ;
 STR W9,[X8,#0]! |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRW-pre.t
$KIT_WRAP ./LB+addr-STRW-pre.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRW-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRW-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRW-reg

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR W0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 MOV X9,#1      | MOV X9,#1   ;
 STR W9,[X2,X7] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRW-reg.t
$KIT_WRAP ./LB+addr-STRW-reg.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRW-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRW-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRW-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRW-sxtw

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                  | P1          ;
 LDR X0,[X1]         | LDR W0,[X2] ;
 EOR X7,X0,X0        | DMB SY      ;
 MOV X9,#1           | MOV X9,#1   ;
 STR W9,[X2,W7,SXTW] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRW-sxtw.t
$KIT_WRAP ./LB+addr-STRW-sxtw.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRW-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRW-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRW-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRW-uxtw

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                  | P1          ;
 LDR X0,[X1]         | LDR W0,[X2] ;
 EOR X7,X0,X0        | DMB SY      ;
 MOV X9,#1           | MOV X9,#1   ;
 STR W9,[X2,W7,UXTW] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRW-uxtw.t
$KIT_WRAP ./LB+addr-STRW-uxtw.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRW-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRX-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRX-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRX-base

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0           | P1          ;
 LDR X0,[X1]  | LDR X0,[X2] ;
 EOR X7,X0,X0 | DMB SY      ;
 MOV X9,#1    | MOV X9,#1   ;
 ADD X8,X2,X7 | STR X9,[X1] ;
 STR X9,[X8]  |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRX-base.t
$KIT_WRAP ./LB+addr-STRX-base.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRX-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRX-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRX-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRX-lsl

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                    | P1          ;
 LDR X0,[X1]           | LDR X0,[X2] ;
 EOR X7,X0,X0          | DMB SY      ;
 MOV X9,#1             | MOV X9,#1   ;
 STR X9,[X2,X7,LSL #3] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRX-lsl.t
$KIT_WRAP ./LB+addr-STRX-lsl.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRX-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRX-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 MOV X9,#1      | MOV X9,#1   ;
 ADD X8,X2,X7   | STR X9,[X1] ;
 STR X9,[X8],#0 |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRX-post.t
$KIT_WRAP ./LB+addr-STRX-post.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRX-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRX-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRX-pre

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 MOV X9,#1       | MOV X9,#1   ;
 ADD X8,X2,X7    | STR X9,[X1] ;
 STR X9,[X8,#0]! |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRX-pre.t
$KIT_WRAP ./LB+addr-STRX-pre.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRX-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRX-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRX-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRX-reg

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 MOV X9,#1      | MOV X9,#1   ;
 STR X9,[X2,X7] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRX-reg.t
$KIT_WRAP ./LB+addr-STRX-reg.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRX-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRX-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRX-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRX-sxtw

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                  | P1          ;
 LDR X0,[X1]         | LDR X0,[X2] ;
 EOR X7,X0,X0        | DMB SY      ;
 MOV X9,#1           | MOV X9,#1   ;
 STR X9,[X2,W7,SXTW] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRX-sxtw.t
$KIT_WRAP ./LB+addr-STRX-sxtw.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRX-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STRX-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STRX-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STRX-uxtw

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                  | P1          ;
 LDR X0,[X1]         | LDR X0,[X2] ;
 EOR X7,X0,X0        | DMB SY      ;
 MOV X9,#1           | MOV X9,#1   ;
 STR X9,[X2,W7,UXTW] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-STRX-uxtw.t
$KIT_WRAP ./LB+addr-STRX-uxtw.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STRX-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-STXR.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-STXR.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-STXR

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X4=0; int32_t 0:X5=0; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 MOV X9,#1       | MOV X9,#1   ;
 ADD X8,X2,X7    | STR X9,[X1] ;
 LDXR X4,[X8]    |             ;
 STXR W5,X9,[X8] |             ;

exists (0:X0=1 /\ 1:X0=1 /\ 0:X5=0)
Generated assembler
EOF
cat LB+addr-STXR.t
$KIT_WRAP ./LB+addr-STXR.exe -q $LITMUSOPTS || echo "KIT: LB+addr-STXR.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr-SWP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+addr-SWP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr-SWP

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 MOV X9,#1      | MOV X9,#1   ;
 ADD X8,X2,X7   | STR X9,[X1] ;
 SWP X9,X4,[X8] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+addr-SWP.t
$KIT_WRAP ./LB+addr-SWP.exe -q $LITMUSOPTS || echo "KIT: LB+addr-SWP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas-cmp-CASAX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+cas-cmp-CASAX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas-cmp-CASAX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1          ;
 LDR X0,[X1]      | LDR X0,[X2] ;
 EOR X10,X0,X0    | DMB SY      ;
 MOV X9,#1        | MOV X9,#1   ;
 CASA X10,X9,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas-cmp-CASAX.t
$KIT_WRAP ./LB+cas-cmp-CASAX.exe -q $LITMUSOPTS || echo "KIT: LB+cas-cmp-CASAX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas-cmp-CASBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+cas-cmp-CASBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas-cmp-CASBW

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRB W0,[X2] ;
 EOR X10,X0,X0    | DMB SY       ;
 MOV X9,#1        | MOV X9,#1    ;
 CASB W10,W9,[X2] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas-cmp-CASBW.t
$KIT_WRAP ./LB+cas-cmp-CASBW.exe -q $LITMUSOPTS || echo "KIT: LB+cas-cmp-CASBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas-cmp-CASHW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+cas-cmp-CASHW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas-cmp-CASHW

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRH W0,[X2] ;
 EOR X10,X0,X0    | DMB SY       ;
 MOV X9,#1        | MOV X9,#1    ;
 CASH W10,W9,[X2] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas-cmp-CASHW.t
$KIT_WRAP ./LB+cas-cmp-CASHW.exe -q $LITMUSOPTS || echo "KIT: LB+cas-cmp-CASHW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas-cmp-CASP1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+cas-cmp-CASP1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas-cmp-CASP1

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X10=0; int64_t 0:X11=0; int64_t 0:X12=0; int64_t 0:X13=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                        | P1          ;
 LDR X0,[X1]               | LDR X0,[X2] ;
 EOR X10,X0,X0             | DMB SY      ;
 MOV X12,#1                | MOV X9,#1   ;
 CASP X10,X11,X12,X13,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas-cmp-CASP1.t
$KIT_WRAP ./LB+cas-cmp-CASP1.exe -q $LITMUSOPTS || echo "KIT: LB+cas-cmp-CASP1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas-cmp-CASP2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+cas-cmp-CASP2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas-cmp-CASP2

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X10=0; int64_t 0:X11=0; int64_t 0:X12=0; int64_t 0:X13=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                        | P1          ;
 LDR X0,[X1]               | LDR X0,[X2] ;
 EOR X11,X0,X0             | DMB SY      ;
 MOV X12,#1                | MOV X9,#1   ;
 CASP X10,X11,X12,X13,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas-cmp-CASP2.t
$KIT_WRAP ./LB+cas-cmp-CASP2.exe -q $LITMUSOPTS || echo "KIT: LB+cas-cmp-CASP2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas-cmp-CASW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+cas-cmp-CASW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas-cmp-CASW

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR W0,[X2] ;
 EOR X10,X0,X0   | DMB SY      ;
 MOV X9,#1       | MOV X9,#1   ;
 CAS W10,W9,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas-cmp-CASW.t
$KIT_WRAP ./LB+cas-cmp-CASW.exe -q $LITMUSOPTS || echo "KIT: LB+cas-cmp-CASW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas-cmp-CASX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+cas-cmp-CASX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas-cmp-CASX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X0,[X2] ;
 EOR X10,X0,X0   | DMB SY      ;
 MOV X9,#1       | MOV X9,#1   ;
 CAS X10,X9,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas-cmp-CASX.t
$KIT_WRAP ./LB+cas-cmp-CASX.exe -q $LITMUSOPTS || echo "KIT: LB+cas-cmp-CASX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-ADDS-BEQ.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-ADDS-BEQ.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-ADDS-BEQ

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0; int64_t 0:X11=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 ADDS X11,X0,#1 | DMB SY      ;
 B.EQ LC00      | MOV X9,#1   ;
 LC00:          | STR X9,[X1] ;
 MOV X9,#1      |             ;
 STR X9,[X2]    |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-ADDS-BEQ.t
$KIT_WRAP ./LB+ctrl-ADDS-BEQ.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-ADDS-BEQ.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-ANDS-BEQ.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-ANDS-BEQ.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-ANDS-BEQ

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0; int64_t 0:X11=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 ANDS X11,X0,#1 | DMB SY      ;
 B.EQ LC00      | MOV X9,#1   ;
 LC00:          | STR X9,[X1] ;
 MOV X9,#1      |             ;
 STR X9,[X2]    |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-ANDS-BEQ.t
$KIT_WRAP ./LB+ctrl-ANDS-BEQ.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-ANDS-BEQ.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-CBNZ-W.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-CBNZ-W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-CBNZ-W

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0           | P1          ;
 LDR X0,[X1]  | LDR X0,[X2] ;
 CBNZ W0,LC00 | DMB SY      ;
 LC00:        | MOV X9,#1   ;
 MOV X9,#1    | STR X9,[X1] ;
 STR X9,[X2]  |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-CBNZ-W.t
$KIT_WRAP ./LB+ctrl-CBNZ-W.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-CBNZ-W.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-CBNZ-X.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-CBNZ-X.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-CBNZ-X

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0           | P1          ;
 LDR X0,[X1]  | LDR X0,[X2] ;
 CBNZ X0,LC00 | DMB SY      ;
 LC00:        | MOV X9,#1   ;
 MOV X9,#1    | STR X9,[X1] ;
 STR X9,[X2]  |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-CBNZ-X.t
$KIT_WRAP ./LB+ctrl-CBNZ-X.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-CBNZ-X.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-CBZ-W.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-CBZ-W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-CBZ-W

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0          | P1          ;
 LDR X0,[X1] | LDR X0,[X2] ;
 CBZ W0,LC00 | DMB SY      ;
 LC00:       | MOV X9,#1   ;
 MOV X9,#1   | STR X9,[X1] ;
 STR X9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-CBZ-W.t
$KIT_WRAP ./LB+ctrl-CBZ-W.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-CBZ-W.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-CBZ-X.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-CBZ-X.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-CBZ-X

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0          | P1          ;
 LDR X0,[X1] | LDR X0,[X2] ;
 CBZ X0,LC00 | DMB SY      ;
 LC00:       | MOV X9,#1   ;
 MOV X9,#1   | STR X9,[X1] ;
 STR X9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-CBZ-X.t
$KIT_WRAP ./LB+ctrl-CBZ-X.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-CBZ-X.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-CMP-BEQ.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-CMP-BEQ.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-CMP-BEQ

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0          | P1          ;
 LDR X0,[X1] | LDR X0,[X2] ;
 CMP X0,#1   | DMB SY      ;
 B.EQ LC00   | MOV X9,#1   ;
 LC00:       | STR X9,[X1] ;
 MOV X9,#1   |             ;
 STR X9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-CMP-BEQ.t
$KIT_WRAP ./LB+ctrl-CMP-BEQ.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-CMP-BEQ.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-CMP-BNE.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-CMP-BNE.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-CMP-BNE

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0          | P1          ;
 LDR X0,[X1] | LDR X0,[X2] ;
 CMP X0,#1   | DMB SY      ;
 B.NE LC00   | MOV X9,#1   ;
 LC00:       | STR X9,[X1] ;
 MOV X9,#1   |             ;
 STR X9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-CMP-BNE.t
$KIT_WRAP ./LB+ctrl-CMP-BNE.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-CMP-BNE.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-CMPW-BGE.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-CMPW-BGE.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-CMPW-BGE

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0          | P1          ;
 LDR X0,[X1] | LDR X0,[X2] ;
 CMP W0,#1   | DMB SY      ;
 B.GE LC00   | MOV X9,#1   ;
 LC00:       | STR X9,[X1] ;
 MOV X9,#1   |             ;
 STR X9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-CMPW-BGE.t
$KIT_WRAP ./LB+ctrl-CMPW-BGE.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-CMPW-BGE.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-CMPreg-BNE.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-CMPreg-BNE.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-CMPreg-BNE

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0          | P1          ;
 LDR X0,[X1] | LDR X0,[X2] ;
 CMP X0,X10  | DMB SY      ;
 B.NE LC00   | MOV X9,#1   ;
 LC00:       | STR X9,[X1] ;
 MOV X9,#1   |             ;
 STR X9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-CMPreg-BNE.t
$KIT_WRAP ./LB+ctrl-CMPreg-BNE.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-CMPreg-BNE.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-EOR-CBNZ.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-EOR-CBNZ.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-EOR-CBNZ

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0           | P1          ;
 LDR X0,[X1]  | LDR X0,[X2] ;
 EOR X7,X0,X0 | DMB SY      ;
 CBNZ X7,LC00 | MOV X9,#1   ;
 LC00:        | STR X9,[X1] ;
 MOV X9,#1    |             ;
 STR X9,[X2]  |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-EOR-CBNZ.t
$KIT_WRAP ./LB+ctrl-EOR-CBNZ.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-EOR-CBNZ.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-SUBS-BEQ.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-SUBS-BEQ.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-SUBS-BEQ

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0; int64_t 0:X11=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 SUBS X11,X0,#1 | DMB SY      ;
 B.EQ LC00      | MOV X9,#1   ;
 LC00:          | STR X9,[X1] ;
 MOV X9,#1      |             ;
 STR X9,[X2]    |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-SUBS-BEQ.t
$KIT_WRAP ./LB+ctrl-SUBS-BEQ.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-SUBS-BEQ.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-TBNZ-X.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-TBNZ-X.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-TBNZ-X

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X0,[X2] ;
 TBNZ X0,#0,LC00 | DMB SY      ;
 LC00:           | MOV X9,#1   ;
 MOV X9,#1       | STR X9,[X1] ;
 STR X9,[X2]     |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-TBNZ-X.t
$KIT_WRAP ./LB+ctrl-TBNZ-X.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-TBNZ-X.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-TBZ-W.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-TBZ-W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-TBZ-W

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 TBZ W0,#3,LC00 | DMB SY      ;
 LC00:          | MOV X9,#1   ;
 MOV X9,#1      | STR X9,[X1] ;
 STR X9,[X2]    |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-TBZ-W.t
$KIT_WRAP ./LB+ctrl-TBZ-W.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-TBZ-W.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-TBZ-X.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-TBZ-X.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-TBZ-X

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 TBZ X0,#0,LC00 | DMB SY      ;
 LC00:          | MOV X9,#1   ;
 MOV X9,#1      | STR X9,[X1] ;
 STR X9,[X2]    |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-TBZ-X.t
$KIT_WRAP ./LB+ctrl-TBZ-X.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-TBZ-X.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-TST-BNE.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-TST-BNE.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-TST-BNE

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0          | P1          ;
 LDR X0,[X1] | LDR X0,[X2] ;
 TST X0,#1   | DMB SY      ;
 B.NE LC00   | MOV X9,#1   ;
 LC00:       | STR X9,[X1] ;
 MOV X9,#1   |             ;
 STR X9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-TST-BNE.t
$KIT_WRAP ./LB+ctrl-TST-BNE.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-TST-BNE.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-none-B.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-none-B.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-none-B

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0          | P1          ;
 LDR X0,[X1] | LDR X0,[X2] ;
 B LC00      | DMB SY      ;
 LC00:       | MOV X9,#1   ;
 MOV X9,#1   | STR X9,[X1] ;
 STR X9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-none-B.t
$KIT_WRAP ./LB+ctrl-none-B.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-none-B.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl-none-flags-kill.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+ctrl-none-flags-kill.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl-none-flags-kill

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X9=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0          | P1          ;
 LDR X0,[X1] | LDR X0,[X2] ;
 CMP X0,#1   | DMB SY      ;
 CMP X10,#0  | MOV X9,#1   ;
 B.EQ LC00   | STR X9,[X1] ;
 LC00:       |             ;
 MOV X9,#1   |             ;
 STR X9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl-none-flags-kill.t
$KIT_WRAP ./LB+ctrl-none-flags-kill.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl-none-flags-kill.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-CASBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-CASBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-CASBW

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRB W0,[X2] ;
 EOR X7,X0,X0     | DMB SY       ;
 ADD X8,X7,#1     | MOV X9,#1    ;
 CASB W10,W8,[X2] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-CASBW.t
$KIT_WRAP ./LB+data-CASBW.exe -q $LITMUSOPTS || echo "KIT: LB+data-CASBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-CASHW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-CASHW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-CASHW

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRH W0,[X2] ;
 EOR X7,X0,X0     | DMB SY       ;
 ADD X8,X7,#1     | MOV X9,#1    ;
 CASH W10,W8,[X2] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-CASHW.t
$KIT_WRAP ./LB+data-CASHW.exe -q $LITMUSOPTS || echo "KIT: LB+data-CASHW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-CASP-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-CASP-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-CASP-read1

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0; int64_t 0:X10=0; int64_t 0:X11=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                      | P1          ;
 LDR X0,[X1]             | LDR X0,[X2] ;
 EOR X7,X0,X0            | DMB SY      ;
 ADD X8,X7,#1            | MOV X9,#1   ;
 MOV X9,#1               | STR X9,[X1] ;
 CASP X10,X11,X8,X9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-CASP-read1.t
$KIT_WRAP ./LB+data-CASP-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-CASP-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-CASP-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-CASP-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-CASP-read2

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0; int64_t 0:X10=0; int64_t 0:X11=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                      | P1             ;
 LDR X0,[X1]             | LDR X0,[X2,#8] ;
 EOR X7,X0,X0            | DMB SY         ;
 ADD X8,X7,#1            | MOV X9,#1      ;
 MOV X9,#1               | STR X9,[X1]    ;
 CASP X10,X11,X8,X9,[X2] |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-CASP-read2.t
$KIT_WRAP ./LB+data-CASP-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-CASP-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-CASW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-CASW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-CASW

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR W0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 ADD X8,X7,#1    | MOV X9,#1   ;
 CAS W10,W8,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-CASW.t
$KIT_WRAP ./LB+data-CASW.exe -q $LITMUSOPTS || echo "KIT: LB+data-CASW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-CASX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-CASX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-CASX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 ADD X8,X7,#1    | MOV X9,#1   ;
 CAS X10,X8,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-CASX.t
$KIT_WRAP ./LB+data-CASX.exe -q $LITMUSOPTS || echo "KIT: LB+data-CASX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-LDADDBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-LDADDBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-LDADDBW

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int32_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1           ;
 LDR X0,[X1]       | LDRB W0,[X2] ;
 EOR X7,X0,X0      | DMB SY       ;
 ADD X8,X7,#1      | MOV X9,#1    ;
 LDADDB W8,W4,[X2] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-LDADDBW.t
$KIT_WRAP ./LB+data-LDADDBW.exe -q $LITMUSOPTS || echo "KIT: LB+data-LDADDBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-LDADDX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-LDADDX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-LDADDX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1          ;
 LDR X0,[X1]      | LDR X0,[X2] ;
 EOR X7,X0,X0     | DMB SY      ;
 ADD X8,X7,#1     | MOV X9,#1   ;
 LDADD X8,X4,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-LDADDX.t
$KIT_WRAP ./LB+data-LDADDX.exe -q $LITMUSOPTS || echo "KIT: LB+data-LDADDX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-LDEORX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-LDEORX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-LDEORX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1          ;
 LDR X0,[X1]      | LDR X0,[X2] ;
 EOR X7,X0,X0     | DMB SY      ;
 ADD X8,X7,#1     | MOV X9,#1   ;
 LDEOR X8,X4,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-LDEORX.t
$KIT_WRAP ./LB+data-LDEORX.exe -q $LITMUSOPTS || echo "KIT: LB+data-LDEORX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-LDSETX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-LDSETX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-LDSETX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1          ;
 LDR X0,[X1]      | LDR X0,[X2] ;
 EOR X7,X0,X0     | DMB SY      ;
 ADD X8,X7,#1     | MOV X9,#1   ;
 LDSET X8,X4,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-LDSETX.t
$KIT_WRAP ./LB+data-LDSETX.exe -q $LITMUSOPTS || echo "KIT: LB+data-LDSETX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-LDSMAXX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-LDSMAXX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-LDSMAXX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1          ;
 LDR X0,[X1]       | LDR X0,[X2] ;
 EOR X7,X0,X0      | DMB SY      ;
 ADD X8,X7,#1      | MOV X9,#1   ;
 LDSMAX X8,X4,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-LDSMAXX.t
$KIT_WRAP ./LB+data-LDSMAXX.exe -q $LITMUSOPTS || echo "KIT: LB+data-LDSMAXX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-LDUMAXX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-LDUMAXX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-LDUMAXX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1          ;
 LDR X0,[X1]       | LDR X0,[X2] ;
 EOR X7,X0,X0      | DMB SY      ;
 ADD X8,X7,#1      | MOV X9,#1   ;
 LDUMAX X8,X4,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-LDUMAXX.t
$KIT_WRAP ./LB+data-LDUMAXX.exe -q $LITMUSOPTS || echo "KIT: LB+data-LDUMAXX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPW-base-dep1-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPW-base-dep1-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPW-base-dep1-read1

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR W0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 ADD X8,X7,#1   | MOV X9,#1   ;
 MOV X9,#1      | STR X9,[X1] ;
 STP W8,W9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPW-base-dep1-read1.t
$KIT_WRAP ./LB+data-STPW-base-dep1-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPW-base-dep1-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPW-base-dep1-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPW-base-dep1-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPW-base-dep1-read2

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1             ;
 LDR X0,[X1]    | LDR W0,[X2,#4] ;
 EOR X7,X0,X0   | DMB SY         ;
 ADD X8,X7,#1   | MOV X9,#1      ;
 MOV X9,#1      | STR X9,[X1]    ;
 STP W8,W9,[X2] |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPW-base-dep1-read2.t
$KIT_WRAP ./LB+data-STPW-base-dep1-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPW-base-dep1-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPW-base-dep2-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPW-base-dep2-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPW-base-dep2-read1

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR W0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 ADD X8,X7,#1   | MOV X9,#1   ;
 MOV X9,#1      | STR X9,[X1] ;
 STP W9,W8,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPW-base-dep2-read1.t
$KIT_WRAP ./LB+data-STPW-base-dep2-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPW-base-dep2-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPW-base-dep2-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPW-base-dep2-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPW-base-dep2-read2

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1             ;
 LDR X0,[X1]    | LDR W0,[X2,#4] ;
 EOR X7,X0,X0   | DMB SY         ;
 ADD X8,X7,#1   | MOV X9,#1      ;
 MOV X9,#1      | STR X9,[X1]    ;
 STP W9,W8,[X2] |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPW-base-dep2-read2.t
$KIT_WRAP ./LB+data-STPW-base-dep2-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPW-base-dep2-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPW-post-dep1-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPW-post-dep1-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPW-post-dep1-read1

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1          ;
 LDR X0,[X1]       | LDR W0,[X2] ;
 EOR X7,X0,X0      | DMB SY      ;
 ADD X8,X7,#1      | MOV X9,#1   ;
 MOV X9,#1         | STR X9,[X1] ;
 STP W8,W9,[X2],#0 |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPW-post-dep1-read1.t
$KIT_WRAP ./LB+data-STPW-post-dep1-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPW-post-dep1-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPW-post-dep1-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPW-post-dep1-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPW-post-dep1-read2

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1             ;
 LDR X0,[X1]       | LDR W0,[X2,#4] ;
 EOR X7,X0,X0      | DMB SY         ;
 ADD X8,X7,#1      | MOV X9,#1      ;
 MOV X9,#1         | STR X9,[X1]    ;
 STP W8,W9,[X2],#0 |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPW-post-dep1-read2.t
$KIT_WRAP ./LB+data-STPW-post-dep1-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPW-post-dep1-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPW-post-dep2-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPW-post-dep2-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPW-post-dep2-read1

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1          ;
 LDR X0,[X1]       | LDR W0,[X2] ;
 EOR X7,X0,X0      | DMB SY      ;
 ADD X8,X7,#1      | MOV X9,#1   ;
 MOV X9,#1         | STR X9,[X1] ;
 STP W9,W8,[X2],#0 |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPW-post-dep2-read1.t
$KIT_WRAP ./LB+data-STPW-post-dep2-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPW-post-dep2-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPW-post-dep2-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPW-post-dep2-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPW-post-dep2-read2

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1             ;
 LDR X0,[X1]       | LDR W0,[X2,#4] ;
 EOR X7,X0,X0      | DMB SY         ;
 ADD X8,X7,#1      | MOV X9,#1      ;
 MOV X9,#1         | STR X9,[X1]    ;
 STP W9,W8,[X2],#0 |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPW-post-dep2-read2.t
$KIT_WRAP ./LB+data-STPW-post-dep2-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPW-post-dep2-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPW-pre-dep1-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPW-pre-dep1-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPW-pre-dep1-read1

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1          ;
 LDR X0,[X1]        | LDR W0,[X2] ;
 EOR X7,X0,X0       | DMB SY      ;
 ADD X8,X7,#1       | MOV X9,#1   ;
 MOV X9,#1          | STR X9,[X1] ;
 STP W8,W9,[X2,#0]! |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPW-pre-dep1-read1.t
$KIT_WRAP ./LB+data-STPW-pre-dep1-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPW-pre-dep1-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPW-pre-dep1-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPW-pre-dep1-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPW-pre-dep1-read2

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1             ;
 LDR X0,[X1]        | LDR W0,[X2,#4] ;
 EOR X7,X0,X0       | DMB SY         ;
 ADD X8,X7,#1       | MOV X9,#1      ;
 MOV X9,#1          | STR X9,[X1]    ;
 STP W8,W9,[X2,#0]! |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPW-pre-dep1-read2.t
$KIT_WRAP ./LB+data-STPW-pre-dep1-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPW-pre-dep1-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPW-pre-dep2-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPW-pre-dep2-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPW-pre-dep2-read1

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1          ;
 LDR X0,[X1]        | LDR W0,[X2] ;
 EOR X7,X0,X0       | DMB SY      ;
 ADD X8,X7,#1       | MOV X9,#1   ;
 MOV X9,#1          | STR X9,[X1] ;
 STP W9,W8,[X2,#0]! |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPW-pre-dep2-read1.t
$KIT_WRAP ./LB+data-STPW-pre-dep2-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPW-pre-dep2-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPW-pre-dep2-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPW-pre-dep2-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPW-pre-dep2-read2

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1             ;
 LDR X0,[X1]        | LDR W0,[X2,#4] ;
 EOR X7,X0,X0       | DMB SY         ;
 ADD X8,X7,#1       | MOV X9,#1      ;
 MOV X9,#1          | STR X9,[X1]    ;
 STP W9,W8,[X2,#0]! |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPW-pre-dep2-read2.t
$KIT_WRAP ./LB+data-STPW-pre-dep2-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPW-pre-dep2-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPX-base-dep1-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPX-base-dep1-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPX-base-dep1-read1

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 ADD X8,X7,#1   | MOV X9,#1   ;
 MOV X9,#1      | STR X9,[X1] ;
 STP X8,X9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPX-base-dep1-read1.t
$KIT_WRAP ./LB+data-STPX-base-dep1-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPX-base-dep1-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPX-base-dep1-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPX-base-dep1-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPX-base-dep1-read2

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1             ;
 LDR X0,[X1]    | LDR X0,[X2,#8] ;
 EOR X7,X0,X0   | DMB SY         ;
 ADD X8,X7,#1   | MOV X9,#1      ;
 MOV X9,#1      | STR X9,[X1]    ;
 STP X8,X9,[X2] |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPX-base-dep1-read2.t
$KIT_WRAP ./LB+data-STPX-base-dep1-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPX-base-dep1-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPX-base-dep2-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPX-base-dep2-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPX-base-dep2-read1

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 ADD X8,X7,#1   | MOV X9,#1   ;
 MOV X9,#1      | STR X9,[X1] ;
 STP X9,X8,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPX-base-dep2-read1.t
$KIT_WRAP ./LB+data-STPX-base-dep2-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPX-base-dep2-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPX-base-dep2-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPX-base-dep2-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPX-base-dep2-read2

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1             ;
 LDR X0,[X1]    | LDR X0,[X2,#8] ;
 EOR X7,X0,X0   | DMB SY         ;
 ADD X8,X7,#1   | MOV X9,#1      ;
 MOV X9,#1      | STR X9,[X1]    ;
 STP X9,X8,[X2] |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPX-base-dep2-read2.t
$KIT_WRAP ./LB+data-STPX-base-dep2-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPX-base-dep2-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPX-post-dep1-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPX-post-dep1-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPX-post-dep1-read1

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1          ;
 LDR X0,[X1]       | LDR X0,[X2] ;
 EOR X7,X0,X0      | DMB SY      ;
 ADD X8,X7,#1      | MOV X9,#1   ;
 MOV X9,#1         | STR X9,[X1] ;
 STP X8,X9,[X2],#0 |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPX-post-dep1-read1.t
$KIT_WRAP ./LB+data-STPX-post-dep1-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPX-post-dep1-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPX-post-dep1-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPX-post-dep1-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPX-post-dep1-read2

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1             ;
 LDR X0,[X1]       | LDR X0,[X2,#8] ;
 EOR X7,X0,X0      | DMB SY         ;
 ADD X8,X7,#1      | MOV X9,#1      ;
 MOV X9,#1         | STR X9,[X1]    ;
 STP X8,X9,[X2],#0 |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPX-post-dep1-read2.t
$KIT_WRAP ./LB+data-STPX-post-dep1-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPX-post-dep1-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPX-post-dep2-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPX-post-dep2-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPX-post-dep2-read1

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1          ;
 LDR X0,[X1]       | LDR X0,[X2] ;
 EOR X7,X0,X0      | DMB SY      ;
 ADD X8,X7,#1      | MOV X9,#1   ;
 MOV X9,#1         | STR X9,[X1] ;
 STP X9,X8,[X2],#0 |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPX-post-dep2-read1.t
$KIT_WRAP ./LB+data-STPX-post-dep2-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPX-post-dep2-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPX-post-dep2-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPX-post-dep2-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPX-post-dep2-read2

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1             ;
 LDR X0,[X1]       | LDR X0,[X2,#8] ;
 EOR X7,X0,X0      | DMB SY         ;
 ADD X8,X7,#1      | MOV X9,#1      ;
 MOV X9,#1         | STR X9,[X1]    ;
 STP X9,X8,[X2],#0 |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPX-post-dep2-read2.t
$KIT_WRAP ./LB+data-STPX-post-dep2-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPX-post-dep2-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPX-pre-dep1-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPX-pre-dep1-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPX-pre-dep1-read1

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1          ;
 LDR X0,[X1]        | LDR X0,[X2] ;
 EOR X7,X0,X0       | DMB SY      ;
 ADD X8,X7,#1       | MOV X9,#1   ;
 MOV X9,#1          | STR X9,[X1] ;
 STP X8,X9,[X2,#0]! |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPX-pre-dep1-read1.t
$KIT_WRAP ./LB+data-STPX-pre-dep1-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPX-pre-dep1-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPX-pre-dep1-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPX-pre-dep1-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPX-pre-dep1-read2

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1             ;
 LDR X0,[X1]        | LDR X0,[X2,#8] ;
 EOR X7,X0,X0       | DMB SY         ;
 ADD X8,X7,#1       | MOV X9,#1      ;
 MOV X9,#1          | STR X9,[X1]    ;
 STP X8,X9,[X2,#0]! |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPX-pre-dep1-read2.t
$KIT_WRAP ./LB+data-STPX-pre-dep1-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPX-pre-dep1-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPX-pre-dep2-read1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPX-pre-dep2-read1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPX-pre-dep2-read1

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1          ;
 LDR X0,[X1]        | LDR X0,[X2] ;
 EOR X7,X0,X0       | DMB SY      ;
 ADD X8,X7,#1       | MOV X9,#1   ;
 MOV X9,#1          | STR X9,[X1] ;
 STP X9,X8,[X2,#0]! |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPX-pre-dep2-read1.t
$KIT_WRAP ./LB+data-STPX-pre-dep2-read1.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPX-pre-dep2-read1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STPX-pre-dep2-read2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STPX-pre-dep2-read2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STPX-pre-dep2-read2

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1             ;
 LDR X0,[X1]        | LDR X0,[X2,#8] ;
 EOR X7,X0,X0       | DMB SY         ;
 ADD X8,X7,#1       | MOV X9,#1      ;
 MOV X9,#1          | STR X9,[X1]    ;
 STP X9,X8,[X2,#0]! |                ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STPX-pre-dep2-read2.t
$KIT_WRAP ./LB+data-STPX-pre-dep2-read2.exe -q $LITMUSOPTS || echo "KIT: LB+data-STPX-pre-dep2-read2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRBW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRBW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRBW-base

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0           | P1           ;
 LDR X0,[X1]  | LDRB W0,[X2] ;
 EOR X7,X0,X0 | DMB SY       ;
 ADD X8,X7,#1 | MOV X9,#1    ;
 STRB W8,[X2] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRBW-base.t
$KIT_WRAP ./LB+data-STRBW-base.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRBW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRBW-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRBW-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRBW-lsl

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRB W0,[X2] ;
 EOR X7,X0,X0     | DMB SY       ;
 ADD X8,X7,#1     | MOV X9,#1    ;
 STRB W8,[X2,X10] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRBW-lsl.t
$KIT_WRAP ./LB+data-STRBW-lsl.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRBW-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRBW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRBW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRBW-post

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1           ;
 LDR X0,[X1]     | LDRB W0,[X2] ;
 EOR X7,X0,X0    | DMB SY       ;
 ADD X8,X7,#1    | MOV X9,#1    ;
 STRB W8,[X2],#0 | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRBW-post.t
$KIT_WRAP ./LB+data-STRBW-post.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRBW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRBW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRBW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRBW-pre

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRB W0,[X2] ;
 EOR X7,X0,X0     | DMB SY       ;
 ADD X8,X7,#1     | MOV X9,#1    ;
 STRB W8,[X2,#0]! | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRBW-pre.t
$KIT_WRAP ./LB+data-STRBW-pre.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRBW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRBW-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRBW-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRBW-reg

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRB W0,[X2] ;
 EOR X7,X0,X0     | DMB SY       ;
 ADD X8,X7,#1     | MOV X9,#1    ;
 STRB W8,[X2,X10] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRBW-reg.t
$KIT_WRAP ./LB+data-STRBW-reg.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRBW-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRBW-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRBW-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRBW-sxtw

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                    | P1           ;
 LDR X0,[X1]           | LDRB W0,[X2] ;
 EOR X7,X0,X0          | DMB SY       ;
 ADD X8,X7,#1          | MOV X9,#1    ;
 STRB W8,[X2,W10,SXTW] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRBW-sxtw.t
$KIT_WRAP ./LB+data-STRBW-sxtw.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRBW-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRBW-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRBW-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRBW-uxtw

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                    | P1           ;
 LDR X0,[X1]           | LDRB W0,[X2] ;
 EOR X7,X0,X0          | DMB SY       ;
 ADD X8,X7,#1          | MOV X9,#1    ;
 STRB W8,[X2,W10,UXTW] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRBW-uxtw.t
$KIT_WRAP ./LB+data-STRBW-uxtw.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRBW-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRHW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRHW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRHW-base

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0           | P1           ;
 LDR X0,[X1]  | LDRH W0,[X2] ;
 EOR X7,X0,X0 | DMB SY       ;
 ADD X8,X7,#1 | MOV X9,#1    ;
 STRH W8,[X2] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRHW-base.t
$KIT_WRAP ./LB+data-STRHW-base.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRHW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRHW-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRHW-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRHW-lsl

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                      | P1           ;
 LDR X0,[X1]             | LDRH W0,[X2] ;
 EOR X7,X0,X0            | DMB SY       ;
 ADD X8,X7,#1            | MOV X9,#1    ;
 STRH W8,[X2,X10,LSL #1] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRHW-lsl.t
$KIT_WRAP ./LB+data-STRHW-lsl.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRHW-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRHW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRHW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRHW-post

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1           ;
 LDR X0,[X1]     | LDRH W0,[X2] ;
 EOR X7,X0,X0    | DMB SY       ;
 ADD X8,X7,#1    | MOV X9,#1    ;
 STRH W8,[X2],#0 | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRHW-post.t
$KIT_WRAP ./LB+data-STRHW-post.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRHW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRHW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRHW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRHW-pre

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRH W0,[X2] ;
 EOR X7,X0,X0     | DMB SY       ;
 ADD X8,X7,#1     | MOV X9,#1    ;
 STRH W8,[X2,#0]! | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRHW-pre.t
$KIT_WRAP ./LB+data-STRHW-pre.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRHW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRHW-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRHW-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRHW-reg

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRH W0,[X2] ;
 EOR X7,X0,X0     | DMB SY       ;
 ADD X8,X7,#1     | MOV X9,#1    ;
 STRH W8,[X2,X10] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRHW-reg.t
$KIT_WRAP ./LB+data-STRHW-reg.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRHW-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRHW-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRHW-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRHW-sxtw

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                    | P1           ;
 LDR X0,[X1]           | LDRH W0,[X2] ;
 EOR X7,X0,X0          | DMB SY       ;
 ADD X8,X7,#1          | MOV X9,#1    ;
 STRH W8,[X2,W10,SXTW] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRHW-sxtw.t
$KIT_WRAP ./LB+data-STRHW-sxtw.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRHW-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRHW-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRHW-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRHW-uxtw

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                    | P1           ;
 LDR X0,[X1]           | LDRH W0,[X2] ;
 EOR X7,X0,X0          | DMB SY       ;
 ADD X8,X7,#1          | MOV X9,#1    ;
 STRH W8,[X2,W10,UXTW] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRHW-uxtw.t
$KIT_WRAP ./LB+data-STRHW-uxtw.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRHW-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRW-base

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0           | P1          ;
 LDR X0,[X1]  | LDR W0,[X2] ;
 EOR X7,X0,X0 | DMB SY      ;
 ADD X8,X7,#1 | MOV X9,#1   ;
 STR W8,[X2]  | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRW-base.t
$KIT_WRAP ./LB+data-STRW-base.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRW-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRW-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRW-lsl

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                     | P1          ;
 LDR X0,[X1]            | LDR W0,[X2] ;
 EOR X7,X0,X0           | DMB SY      ;
 ADD X8,X7,#1           | MOV X9,#1   ;
 STR W8,[X2,X10,LSL #2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRW-lsl.t
$KIT_WRAP ./LB+data-STRW-lsl.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRW-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRW-post

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR W0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 ADD X8,X7,#1   | MOV X9,#1   ;
 STR W8,[X2],#0 | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRW-post.t
$KIT_WRAP ./LB+data-STRW-post.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRW-pre

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR W0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 ADD X8,X7,#1    | MOV X9,#1   ;
 STR W8,[X2,#0]! | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRW-pre.t
$KIT_WRAP ./LB+data-STRW-pre.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRW-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRW-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRW-reg

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR W0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 ADD X8,X7,#1    | MOV X9,#1   ;
 STR W8,[X2,X10] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRW-reg.t
$KIT_WRAP ./LB+data-STRW-reg.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRW-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRW-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRW-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRW-sxtw

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                   | P1          ;
 LDR X0,[X1]          | LDR W0,[X2] ;
 EOR X7,X0,X0         | DMB SY      ;
 ADD X8,X7,#1         | MOV X9,#1   ;
 STR W8,[X2,W10,SXTW] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRW-sxtw.t
$KIT_WRAP ./LB+data-STRW-sxtw.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRW-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRW-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRW-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRW-uxtw

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                   | P1          ;
 LDR X0,[X1]          | LDR W0,[X2] ;
 EOR X7,X0,X0         | DMB SY      ;
 ADD X8,X7,#1         | MOV X9,#1   ;
 STR W8,[X2,W10,UXTW] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRW-uxtw.t
$KIT_WRAP ./LB+data-STRW-uxtw.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRW-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRX-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRX-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRX-base

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0           | P1          ;
 LDR X0,[X1]  | LDR X0,[X2] ;
 EOR X7,X0,X0 | DMB SY      ;
 ADD X8,X7,#1 | MOV X9,#1   ;
 STR X8,[X2]  | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRX-base.t
$KIT_WRAP ./LB+data-STRX-base.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRX-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRX-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRX-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRX-lsl

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                     | P1          ;
 LDR X0,[X1]            | LDR X0,[X2] ;
 EOR X7,X0,X0           | DMB SY      ;
 ADD X8,X7,#1           | MOV X9,#1   ;
 STR X8,[X2,X10,LSL #3] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRX-lsl.t
$KIT_WRAP ./LB+data-STRX-lsl.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRX-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRX-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 ADD X8,X7,#1   | MOV X9,#1   ;
 STR X8,[X2],#0 | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRX-post.t
$KIT_WRAP ./LB+data-STRX-post.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRX-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRX-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRX-pre

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 ADD X8,X7,#1    | MOV X9,#1   ;
 STR X8,[X2,#0]! | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRX-pre.t
$KIT_WRAP ./LB+data-STRX-pre.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRX-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRX-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRX-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRX-reg

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 ADD X8,X7,#1    | MOV X9,#1   ;
 STR X8,[X2,X10] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRX-reg.t
$KIT_WRAP ./LB+data-STRX-reg.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRX-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRX-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRX-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRX-sxtw

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                   | P1          ;
 LDR X0,[X1]          | LDR X0,[X2] ;
 EOR X7,X0,X0         | DMB SY      ;
 ADD X8,X7,#1         | MOV X9,#1   ;
 STR X8,[X2,W10,SXTW] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRX-sxtw.t
$KIT_WRAP ./LB+data-STRX-sxtw.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRX-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STRX-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STRX-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STRX-uxtw

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                   | P1          ;
 LDR X0,[X1]          | LDR X0,[X2] ;
 EOR X7,X0,X0         | DMB SY      ;
 ADD X8,X7,#1         | MOV X9,#1   ;
 STR X8,[X2,W10,UXTW] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-STRX-uxtw.t
$KIT_WRAP ./LB+data-STRX-uxtw.exe -q $LITMUSOPTS || echo "KIT: LB+data-STRX-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STXP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STXP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STXP

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X4=0; int32_t 0:X5=0; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X9=0; int64_t 0:X11=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1          ;
 LDR X0,[X1]        | LDR X0,[X2] ;
 EOR X7,X0,X0       | DMB SY      ;
 ADD X8,X7,#1       | MOV X9,#1   ;
 MOV X9,#1          | STR X9,[X1] ;
 LDXP X4,X11,[X2]   |             ;
 STXP W5,X8,X9,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1 /\ 0:X5=0)
Generated assembler
EOF
cat LB+data-STXP.t
$KIT_WRAP ./LB+data-STXP.exe -q $LITMUSOPTS || echo "KIT: LB+data-STXP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STXRBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STXRBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STXRBW

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int32_t 0:X4=0; int32_t 0:X5=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRB W0,[X2] ;
 EOR X7,X0,X0     | DMB SY       ;
 ADD X8,X7,#1     | MOV X9,#1    ;
 LDXRB W4,[X2]    | STR X9,[X1]  ;
 STXRB W5,W8,[X2] |              ;

exists (0:X0=1 /\ 1:X0=1 /\ 0:X5=0)
Generated assembler
EOF
cat LB+data-STXRBW.t
$KIT_WRAP ./LB+data-STXRBW.exe -q $LITMUSOPTS || echo "KIT: LB+data-STXRBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STXRHW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STXRHW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STXRHW

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int32_t 0:X4=0; int32_t 0:X5=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1           ;
 LDR X0,[X1]      | LDRH W0,[X2] ;
 EOR X7,X0,X0     | DMB SY       ;
 ADD X8,X7,#1     | MOV X9,#1    ;
 LDXRH W4,[X2]    | STR X9,[X1]  ;
 STXRH W5,W8,[X2] |              ;

exists (0:X0=1 /\ 1:X0=1 /\ 0:X5=0)
Generated assembler
EOF
cat LB+data-STXRHW.t
$KIT_WRAP ./LB+data-STXRHW.exe -q $LITMUSOPTS || echo "KIT: LB+data-STXRHW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STXRW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STXRW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STXRW

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int32_t 0:X4=0; int32_t 0:X5=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR W0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 ADD X8,X7,#1    | MOV X9,#1   ;
 LDXR W4,[X2]    | STR X9,[X1] ;
 STXR W5,W8,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1 /\ 0:X5=0)
Generated assembler
EOF
cat LB+data-STXRW.t
$KIT_WRAP ./LB+data-STXRW.exe -q $LITMUSOPTS || echo "KIT: LB+data-STXRW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-STXRX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-STXRX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-STXRX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X4=0; int32_t 0:X5=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X0,[X2] ;
 EOR X7,X0,X0    | DMB SY      ;
 ADD X8,X7,#1    | MOV X9,#1   ;
 LDXR X4,[X2]    | STR X9,[X1] ;
 STXR W5,X8,[X2] |             ;

exists (0:X0=1 /\ 1:X0=1 /\ 0:X5=0)
Generated assembler
EOF
cat LB+data-STXRX.t
$KIT_WRAP ./LB+data-STXRX.exe -q $LITMUSOPTS || echo "KIT: LB+data-STXRX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-SWPBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-SWPBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-SWPBW

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int32_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1           ;
 LDR X0,[X1]     | LDRB W0,[X2] ;
 EOR X7,X0,X0    | DMB SY       ;
 ADD X8,X7,#1    | MOV X9,#1    ;
 SWPB W8,W4,[X2] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-SWPBW.t
$KIT_WRAP ./LB+data-SWPBW.exe -q $LITMUSOPTS || echo "KIT: LB+data-SWPBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-SWPHW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-SWPHW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-SWPHW

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int32_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1           ;
 LDR X0,[X1]     | LDRH W0,[X2] ;
 EOR X7,X0,X0    | DMB SY       ;
 ADD X8,X7,#1    | MOV X9,#1    ;
 SWPH W8,W4,[X2] | STR X9,[X1]  ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-SWPHW.t
$KIT_WRAP ./LB+data-SWPHW.exe -q $LITMUSOPTS || echo "KIT: LB+data-SWPHW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-SWPW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-SWPW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-SWPW

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int32_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int32_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR W0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 ADD X8,X7,#1   | MOV X9,#1   ;
 SWP W8,W4,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-SWPW.t
$KIT_WRAP ./LB+data-SWPW.exe -q $LITMUSOPTS || echo "KIT: LB+data-SWPW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-SWPX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+data-SWPX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-SWPX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X4=0; int64_t 0:X7=0; int64_t 0:X8=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 EOR X7,X0,X0   | DMB SY      ;
 ADD X8,X7,#1   | MOV X9,#1   ;
 SWP X8,X4,[X2] | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data-SWPX.t
$KIT_WRAP ./LB+data-SWPX.exe -q $LITMUSOPTS || echo "KIT: LB+data-SWPX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+pick-CSEL-src1-sel-data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+pick-CSEL-src1-sel-data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+pick-CSEL-src1-sel-data

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0; int64_t 0:X11=1;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1          ;
 LDR X0,[X1]       | LDR X0,[X2] ;
 EOR X7,X0,X0      | DMB SY      ;
 ADD X7,X7,#1      | MOV X9,#1   ;
 CMP X10,#0        | STR X9,[X1] ;
 CSEL X8,X7,X11,EQ |             ;
 STR X8,[X2]       |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+pick-CSEL-src1-sel-data.t
$KIT_WRAP ./LB+pick-CSEL-src1-sel-data.exe -q $LITMUSOPTS || echo "KIT: LB+pick-CSEL-src1-sel-data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+pick-CSEL-src2-unsel-data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+pick-CSEL-src2-unsel-data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+pick-CSEL-src2-unsel-data

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X8=0; int64_t 0:X10=0; int64_t 0:X11=1;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1          ;
 LDR X0,[X1]       | LDR X0,[X2] ;
 EOR X7,X0,X0      | DMB SY      ;
 ADD X7,X7,#1      | MOV X9,#1   ;
 CMP X10,#0        | STR X9,[X1] ;
 CSEL X8,X11,X7,EQ |             ;
 STR X8,[X2]       |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+pick-CSEL-src2-unsel-data.t
$KIT_WRAP ./LB+pick-CSEL-src2-unsel-data.exe -q $LITMUSOPTS || echo "KIT: LB+pick-CSEL-src2-unsel-data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+pick-cond-CSEL-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+pick-cond-CSEL-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+pick-cond-CSEL-addr

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X8=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1          ;
 LDR X0,[X1]        | LDR X0,[X2] ;
 CMP X0,#1          | DMB SY      ;
 CSEL X8,XZR,XZR,EQ | MOV X9,#1   ;
 MOV X9,#1          | STR X9,[X1] ;
 STR X9,[X2,X8]     |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+pick-cond-CSEL-addr.t
$KIT_WRAP ./LB+pick-cond-CSEL-addr.exe -q $LITMUSOPTS || echo "KIT: LB+pick-cond-CSEL-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+pick-cond-CSEL-data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+pick-cond-CSEL-data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+pick-cond-CSEL-data

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X8=0; int64_t 0:X10=1; int64_t 0:X13=-1; int64_t 0:X14=-2;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                 | P1          ;
 LDR X0,[X1]        | LDR X0,[X2] ;
 CMP X0,#1          | DMB SY      ;
 CSEL X8,X10,X10,EQ | MOV X9,#1   ;
 STR X8,[X2]        | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+pick-cond-CSEL-data.t
$KIT_WRAP ./LB+pick-cond-CSEL-data.exe -q $LITMUSOPTS || echo "KIT: LB+pick-cond-CSEL-data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+pick-cond-CSET-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+pick-cond-CSET-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+pick-cond-CSET-addr

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X8=0; int64_t 0:X9=0; int64_t 0:X12=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X0,[X2] ;
 CMP X0,#1       | DMB SY      ;
 CSET X8,EQ      | MOV X9,#1   ;
 EOR X12,X8,X8   | STR X9,[X1] ;
 MOV X9,#1       |             ;
 STR X9,[X2,X12] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+pick-cond-CSET-addr.t
$KIT_WRAP ./LB+pick-cond-CSET-addr.exe -q $LITMUSOPTS || echo "KIT: LB+pick-cond-CSET-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+pick-cond-CSINC-data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+pick-cond-CSINC-data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+pick-cond-CSINC-data

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X8=0; int64_t 0:X10=1; int64_t 0:X13=-1; int64_t 0:X14=-2;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                  | P1          ;
 LDR X0,[X1]         | LDR X0,[X2] ;
 CMP X0,#1           | DMB SY      ;
 CSINC X8,X10,XZR,EQ | MOV X9,#1   ;
 STR X8,[X2]         | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+pick-cond-CSINC-data.t
$KIT_WRAP ./LB+pick-cond-CSINC-data.exe -q $LITMUSOPTS || echo "KIT: LB+pick-cond-CSINC-data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+pick-cond-CSINV-data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+pick-cond-CSINV-data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+pick-cond-CSINV-data

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X8=0; int64_t 0:X10=1; int64_t 0:X13=-1; int64_t 0:X14=-2;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                  | P1          ;
 LDR X0,[X1]         | LDR X0,[X2] ;
 CMP X0,#1           | DMB SY      ;
 CSINV X8,X10,X14,EQ | MOV X9,#1   ;
 STR X8,[X2]         | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+pick-cond-CSINV-data.t
$KIT_WRAP ./LB+pick-cond-CSINV-data.exe -q $LITMUSOPTS || echo "KIT: LB+pick-cond-CSINV-data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+pick-cond-CSNEG-data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+pick-cond-CSNEG-data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+pick-cond-CSNEG-data

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X8=0; int64_t 0:X10=1; int64_t 0:X13=-1; int64_t 0:X14=-2;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                  | P1          ;
 LDR X0,[X1]         | LDR X0,[X2] ;
 CMP X0,#1           | DMB SY      ;
 CSNEG X8,X10,X13,EQ | MOV X9,#1   ;
 STR X8,[X2]         | STR X9,[X1] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+pick-cond-CSNEG-data.t
$KIT_WRAP ./LB+pick-cond-CSNEG-data.exe -q $LITMUSOPTS || echo "KIT: LB+pick-cond-CSNEG-data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+wb-data-STPX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+wb-data-STPX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+wb-data-STPX-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0                | P1          ;
 LDR X0,[X1]       | LDR X0,[X2] ;
 STP X0,X0,[X3],#0 | DMB SY      ;
 SUB X7,X3,X3      | MOV X9,#1   ;
 MOV X9,#1         | STR X9,[X1] ;
 STR X9,[X2,X7]    |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+wb-data-STPX-post.t
$KIT_WRAP ./LB+wb-data-STPX-post.exe -q $LITMUSOPTS || echo "KIT: LB+wb-data-STPX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+wb-data-STRBW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+wb-data-STRBW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+wb-data-STRBW-post

{
 int64_t x=0;
 int64_t y=0;
 int8_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X0,[X2] ;
 STRB W0,[X3],#0 | DMB SY      ;
 SUB X7,X3,X3    | MOV X9,#1   ;
 MOV X9,#1       | STR X9,[X1] ;
 STR X9,[X2,X7]  |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+wb-data-STRBW-post.t
$KIT_WRAP ./LB+wb-data-STRBW-post.exe -q $LITMUSOPTS || echo "KIT: LB+wb-data-STRBW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+wb-data-STRBW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+wb-data-STRBW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+wb-data-STRBW-pre

{
 int64_t x=0;
 int64_t y=0;
 int8_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0               | P1          ;
 LDR X0,[X1]      | LDR X0,[X2] ;
 STRB W0,[X3,#0]! | DMB SY      ;
 SUB X7,X3,X3     | MOV X9,#1   ;
 MOV X9,#1        | STR X9,[X1] ;
 STR X9,[X2,X7]   |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+wb-data-STRBW-pre.t
$KIT_WRAP ./LB+wb-data-STRBW-pre.exe -q $LITMUSOPTS || echo "KIT: LB+wb-data-STRBW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+wb-data-STRX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+wb-data-STRX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+wb-data-STRX-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0             | P1          ;
 LDR X0,[X1]    | LDR X0,[X2] ;
 STR X0,[X3],#0 | DMB SY      ;
 SUB X7,X3,X3   | MOV X9,#1   ;
 MOV X9,#1      | STR X9,[X1] ;
 STR X9,[X2,X7] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+wb-data-STRX-post.t
$KIT_WRAP ./LB+wb-data-STRX-post.exe -q $LITMUSOPTS || echo "KIT: LB+wb-data-STRX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+wb-data-STRX-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/LB+wb-data-STRX-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+wb-data-STRX-pre

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 int64_t 0:X0=0; 0:X1=x; 0:X2=y; 0:X3=z; int64_t 0:X7=0; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X1=x; 1:X2=y; int64_t 1:X9=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X0,[X2] ;
 STR X0,[X3,#0]! | DMB SY      ;
 SUB X7,X3,X3    | MOV X9,#1   ;
 MOV X9,#1       | STR X9,[X1] ;
 STR X9,[X2,X7]  |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+wb-data-STRX-pre.t
$KIT_WRAP ./LB+wb-data-STRX-pre.exe -q $LITMUSOPTS || echo "KIT: LB+wb-data-STRX-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-CASAX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-CASAX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-CASAX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | ADD X8,X6,X7    ;
 STR X9,[X2] | CASA X5,X9,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-CASAX.t
$KIT_WRAP ./MP+addr-CASAX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-CASAX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-CASBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-CASBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-CASBW

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0           | P1              ;
 MOV X9,#1    | LDR X0,[X2]     ;
 STRB W9,[X1] | EOR X7,X0,X0    ;
 DMB ST       | ADD X8,X6,X7    ;
 STR X9,[X2]  | CASB W5,W9,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-CASBW.t
$KIT_WRAP ./MP+addr-CASBW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-CASBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-CASHW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-CASHW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-CASHW

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0           | P1              ;
 MOV X9,#1    | LDR X0,[X2]     ;
 STRH W9,[X1] | EOR X7,X0,X0    ;
 DMB ST       | ADD X8,X6,X7    ;
 STR X9,[X2]  | CASH W5,W9,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-CASHW.t
$KIT_WRAP ./MP+addr-CASHW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-CASHW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-CASPW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-CASPW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-CASPW

{
 int32_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0;
}
 P0          | P1                      ;
 MOV X9,#1   | LDR X0,[X2]             ;
 STR W9,[X1] | EOR X7,X0,X0            ;
 DMB ST      | ADD X8,X6,X7            ;
 STR X9,[X2] | CASP W4,W5,W10,W11,[X8] ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+addr-CASPW.t
$KIT_WRAP ./MP+addr-CASPW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-CASPW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-CASPX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-CASPX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-CASPX

{
 int64_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0;
}
 P0          | P1                      ;
 MOV X9,#1   | LDR X0,[X2]             ;
 STR X9,[X1] | EOR X7,X0,X0            ;
 DMB ST      | ADD X8,X6,X7            ;
 STR X9,[X2] | CASP X4,X5,X10,X11,[X8] ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+addr-CASPX.t
$KIT_WRAP ./MP+addr-CASPX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-CASPX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-CASW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-CASW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-CASW

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR W9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | ADD X8,X6,X7   ;
 STR X9,[X2] | CAS W5,W9,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-CASW.t
$KIT_WRAP ./MP+addr-CASW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-CASW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-CASX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-CASX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-CASX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | ADD X8,X6,X7   ;
 STR X9,[X2] | CAS X5,X9,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-CASX.t
$KIT_WRAP ./MP+addr-CASX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-CASX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDADDAX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDADDAX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDADDAX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | ADD X8,X6,X7      ;
 STR X9,[X2] | LDADDA X9,X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDADDAX.t
$KIT_WRAP ./MP+addr-LDADDAX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDADDAX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDADDBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDADDBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDADDBW

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0           | P1                ;
 MOV X9,#1    | LDR X0,[X2]       ;
 STRB W9,[X1] | EOR X7,X0,X0      ;
 DMB ST       | ADD X8,X6,X7      ;
 STR X9,[X2]  | LDADDB W9,W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDADDBW.t
$KIT_WRAP ./MP+addr-LDADDBW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDADDBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDADDHW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDADDHW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDADDHW

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0           | P1                ;
 MOV X9,#1    | LDR X0,[X2]       ;
 STRH W9,[X1] | EOR X7,X0,X0      ;
 DMB ST       | ADD X8,X6,X7      ;
 STR X9,[X2]  | LDADDH W9,W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDADDHW.t
$KIT_WRAP ./MP+addr-LDADDHW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDADDHW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDADDW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDADDW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDADDW

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDR X0,[X2]      ;
 STR W9,[X1] | EOR X7,X0,X0     ;
 DMB ST      | ADD X8,X6,X7     ;
 STR X9,[X2] | LDADD W9,W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDADDW.t
$KIT_WRAP ./MP+addr-LDADDW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDADDW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDADDX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDADDX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDADDX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDR X0,[X2]      ;
 STR X9,[X1] | EOR X7,X0,X0     ;
 DMB ST      | ADD X8,X6,X7     ;
 STR X9,[X2] | LDADD X9,X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDADDX.t
$KIT_WRAP ./MP+addr-LDADDX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDADDX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDAPRBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDAPRBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDAPRBW

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1             ;
 MOV X9,#1    | LDR X0,[X2]    ;
 STRB W9,[X1] | EOR X7,X0,X0   ;
 DMB ST       | ADD X8,X6,X7   ;
 STR X9,[X2]  | LDAPRB W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDAPRBW.t
$KIT_WRAP ./MP+addr-LDAPRBW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDAPRBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDAPRHW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDAPRHW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDAPRHW

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1             ;
 MOV X9,#1    | LDR X0,[X2]    ;
 STRH W9,[X1] | EOR X7,X0,X0   ;
 DMB ST       | ADD X8,X6,X7   ;
 STR X9,[X2]  | LDAPRH W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDAPRHW.t
$KIT_WRAP ./MP+addr-LDAPRHW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDAPRHW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDAPRW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDAPRW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDAPRW

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1            ;
 MOV X9,#1   | LDR X0,[X2]   ;
 STR W9,[X1] | EOR X7,X0,X0  ;
 DMB ST      | ADD X8,X6,X7  ;
 STR X9,[X2] | LDAPR W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDAPRW.t
$KIT_WRAP ./MP+addr-LDAPRW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDAPRW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDAPRX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDAPRX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDAPRX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1            ;
 MOV X9,#1   | LDR X0,[X2]   ;
 STR X9,[X1] | EOR X7,X0,X0  ;
 DMB ST      | ADD X8,X6,X7  ;
 STR X9,[X2] | LDAPR X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDAPRX.t
$KIT_WRAP ./MP+addr-LDAPRX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDAPRX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDARBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDARBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDARBW

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1            ;
 MOV X9,#1    | LDR X0,[X2]   ;
 STRB W9,[X1] | EOR X7,X0,X0  ;
 DMB ST       | ADD X8,X6,X7  ;
 STR X9,[X2]  | LDARB W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDARBW.t
$KIT_WRAP ./MP+addr-LDARBW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDARBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDARHW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDARHW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDARHW

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1            ;
 MOV X9,#1    | LDR X0,[X2]   ;
 STRH W9,[X1] | EOR X7,X0,X0  ;
 DMB ST       | ADD X8,X6,X7  ;
 STR X9,[X2]  | LDARH W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDARHW.t
$KIT_WRAP ./MP+addr-LDARHW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDARHW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDARW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDARW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDARW

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1           ;
 MOV X9,#1   | LDR X0,[X2]  ;
 STR W9,[X1] | EOR X7,X0,X0 ;
 DMB ST      | ADD X8,X6,X7 ;
 STR X9,[X2] | LDAR W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDARW.t
$KIT_WRAP ./MP+addr-LDARW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDARW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDARX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDARX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDARX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1           ;
 MOV X9,#1   | LDR X0,[X2]  ;
 STR X9,[X1] | EOR X7,X0,X0 ;
 DMB ST      | ADD X8,X6,X7 ;
 STR X9,[X2] | LDAR X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDARX.t
$KIT_WRAP ./MP+addr-LDARX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDARX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDAXP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDAXP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDAXP

{
 int64_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDR X0,[X2]      ;
 STR X9,[X1] | EOR X7,X0,X0     ;
 DMB ST      | ADD X8,X6,X7     ;
 STR X9,[X2] | LDAXP X5,X4,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDAXP.t
$KIT_WRAP ./MP+addr-LDAXP.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDAXP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDAXRX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDAXRX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDAXRX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1            ;
 MOV X9,#1   | LDR X0,[X2]   ;
 STR X9,[X1] | EOR X7,X0,X0  ;
 DMB ST      | ADD X8,X6,X7  ;
 STR X9,[X2] | LDAXR X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDAXRX.t
$KIT_WRAP ./MP+addr-LDAXRX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDAXRX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDCLRX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDCLRX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDCLRX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDR X0,[X2]      ;
 STR X9,[X1] | EOR X7,X0,X0     ;
 DMB ST      | ADD X8,X6,X7     ;
 STR X9,[X2] | LDCLR X9,X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDCLRX.t
$KIT_WRAP ./MP+addr-LDCLRX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDCLRX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDEORX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDEORX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDEORX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDR X0,[X2]      ;
 STR X9,[X1] | EOR X7,X0,X0     ;
 DMB ST      | ADD X8,X6,X7     ;
 STR X9,[X2] | LDEOR X9,X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDEORX.t
$KIT_WRAP ./MP+addr-LDEORX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDEORX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDPSWX-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDPSWX-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDPSWX-base

{
 int32_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDR X0,[X2]      ;
 STR W9,[X1] | EOR X7,X0,X0     ;
 DMB ST      | ADD X8,X6,X7     ;
 STR X9,[X2] | LDPSW X5,X4,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDPSWX-base.t
$KIT_WRAP ./MP+addr-LDPSWX-base.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDPSWX-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDPSWX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDPSWX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDPSWX-post

{
 int32_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1                  ;
 MOV X9,#1   | LDR X0,[X2]         ;
 STR W9,[X1] | EOR X7,X0,X0        ;
 DMB ST      | ADD X8,X6,X7        ;
 STR X9,[X2] | LDPSW X5,X4,[X8],#0 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDPSWX-post.t
$KIT_WRAP ./MP+addr-LDPSWX-post.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDPSWX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDPSWX-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDPSWX-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDPSWX-pre

{
 int32_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1                   ;
 MOV X9,#1   | LDR X0,[X2]          ;
 STR W9,[X1] | EOR X7,X0,X0         ;
 DMB ST      | ADD X8,X6,X7         ;
 STR X9,[X2] | LDPSW X5,X4,[X8,#0]! ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDPSWX-pre.t
$KIT_WRAP ./MP+addr-LDPSWX-pre.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDPSWX-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDPW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDPW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDPW-base

{
 int32_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X4=0; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR W9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | ADD X8,X6,X7   ;
 STR X9,[X2] | LDP W5,W4,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDPW-base.t
$KIT_WRAP ./MP+addr-LDPW-base.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDPW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDPW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDPW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDPW-post

{
 int32_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X4=0; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR W9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | ADD X8,X6,X7      ;
 STR X9,[X2] | LDP W5,W4,[X8],#0 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDPW-post.t
$KIT_WRAP ./MP+addr-LDPW-post.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDPW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDPW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDPW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDPW-pre

{
 int32_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X4=0; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR W9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | ADD X8,X6,X7       ;
 STR X9,[X2] | LDP W5,W4,[X8,#0]! ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDPW-pre.t
$KIT_WRAP ./MP+addr-LDPW-pre.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDPW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDPX-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDPX-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDPX-base

{
 int64_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | ADD X8,X6,X7   ;
 STR X9,[X2] | LDP X5,X4,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDPX-base.t
$KIT_WRAP ./MP+addr-LDPX-base.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDPX-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDPX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDPX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDPX-post

{
 int64_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | ADD X8,X6,X7      ;
 STR X9,[X2] | LDP X5,X4,[X8],#0 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDPX-post.t
$KIT_WRAP ./MP+addr-LDPX-post.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDPX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDPX-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDPX-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDPX-pre

{
 int64_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | ADD X8,X6,X7       ;
 STR X9,[X2] | LDP X5,X4,[X8,#0]! ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDPX-pre.t
$KIT_WRAP ./MP+addr-LDPX-pre.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDPX-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRBW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRBW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRBW-base

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1           ;
 MOV X9,#1    | LDR X0,[X2]  ;
 STRB W9,[X1] | EOR X7,X0,X0 ;
 DMB ST       | ADD X8,X6,X7 ;
 STR X9,[X2]  | LDRB W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRBW-base.t
$KIT_WRAP ./MP+addr-LDRBW-base.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRBW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRBW-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRBW-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRBW-lsl

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1              ;
 MOV X9,#1    | LDR X0,[X2]     ;
 STRB W9,[X1] | EOR X7,X0,X0    ;
 DMB ST       | LDRB W5,[X6,X7] ;
 STR X9,[X2]  |                 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRBW-lsl.t
$KIT_WRAP ./MP+addr-LDRBW-lsl.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRBW-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRBW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRBW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRBW-post

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1              ;
 MOV X9,#1    | LDR X0,[X2]     ;
 STRB W9,[X1] | EOR X7,X0,X0    ;
 DMB ST       | ADD X8,X6,X7    ;
 STR X9,[X2]  | LDRB W5,[X8],#0 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRBW-post.t
$KIT_WRAP ./MP+addr-LDRBW-post.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRBW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRBW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRBW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRBW-pre

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1               ;
 MOV X9,#1    | LDR X0,[X2]      ;
 STRB W9,[X1] | EOR X7,X0,X0     ;
 DMB ST       | ADD X8,X6,X7     ;
 STR X9,[X2]  | LDRB W5,[X8,#0]! ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRBW-pre.t
$KIT_WRAP ./MP+addr-LDRBW-pre.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRBW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRBW-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRBW-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRBW-reg

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1              ;
 MOV X9,#1    | LDR X0,[X2]     ;
 STRB W9,[X1] | EOR X7,X0,X0    ;
 DMB ST       | LDRB W5,[X6,X7] ;
 STR X9,[X2]  |                 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRBW-reg.t
$KIT_WRAP ./MP+addr-LDRBW-reg.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRBW-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRBW-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRBW-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRBW-sxtw

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1                   ;
 MOV X9,#1    | LDR X0,[X2]          ;
 STRB W9,[X1] | EOR X7,X0,X0         ;
 DMB ST       | LDRB W5,[X6,W7,SXTW] ;
 STR X9,[X2]  |                      ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRBW-sxtw.t
$KIT_WRAP ./MP+addr-LDRBW-sxtw.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRBW-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRBW-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRBW-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRBW-uxtw

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1                   ;
 MOV X9,#1    | LDR X0,[X2]          ;
 STRB W9,[X1] | EOR X7,X0,X0         ;
 DMB ST       | LDRB W5,[X6,W7,UXTW] ;
 STR X9,[X2]  |                      ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRBW-uxtw.t
$KIT_WRAP ./MP+addr-LDRBW-uxtw.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRBW-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRHW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRHW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRHW-base

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1           ;
 MOV X9,#1    | LDR X0,[X2]  ;
 STRH W9,[X1] | EOR X7,X0,X0 ;
 DMB ST       | ADD X8,X6,X7 ;
 STR X9,[X2]  | LDRH W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRHW-base.t
$KIT_WRAP ./MP+addr-LDRHW-base.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRHW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRHW-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRHW-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRHW-lsl

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1                     ;
 MOV X9,#1    | LDR X0,[X2]            ;
 STRH W9,[X1] | EOR X7,X0,X0           ;
 DMB ST       | LDRH W5,[X6,X7,LSL #1] ;
 STR X9,[X2]  |                        ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRHW-lsl.t
$KIT_WRAP ./MP+addr-LDRHW-lsl.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRHW-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRHW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRHW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRHW-post

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1              ;
 MOV X9,#1    | LDR X0,[X2]     ;
 STRH W9,[X1] | EOR X7,X0,X0    ;
 DMB ST       | ADD X8,X6,X7    ;
 STR X9,[X2]  | LDRH W5,[X8],#0 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRHW-post.t
$KIT_WRAP ./MP+addr-LDRHW-post.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRHW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRHW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRHW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRHW-pre

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1               ;
 MOV X9,#1    | LDR X0,[X2]      ;
 STRH W9,[X1] | EOR X7,X0,X0     ;
 DMB ST       | ADD X8,X6,X7     ;
 STR X9,[X2]  | LDRH W5,[X8,#0]! ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRHW-pre.t
$KIT_WRAP ./MP+addr-LDRHW-pre.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRHW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRHW-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRHW-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRHW-reg

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1              ;
 MOV X9,#1    | LDR X0,[X2]     ;
 STRH W9,[X1] | EOR X7,X0,X0    ;
 DMB ST       | LDRH W5,[X6,X7] ;
 STR X9,[X2]  |                 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRHW-reg.t
$KIT_WRAP ./MP+addr-LDRHW-reg.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRHW-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRHW-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRHW-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRHW-sxtw

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1                   ;
 MOV X9,#1    | LDR X0,[X2]          ;
 STRH W9,[X1] | EOR X7,X0,X0         ;
 DMB ST       | LDRH W5,[X6,W7,SXTW] ;
 STR X9,[X2]  |                      ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRHW-sxtw.t
$KIT_WRAP ./MP+addr-LDRHW-sxtw.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRHW-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRHW-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRHW-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRHW-uxtw

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1                   ;
 MOV X9,#1    | LDR X0,[X2]          ;
 STRH W9,[X1] | EOR X7,X0,X0         ;
 DMB ST       | LDRH W5,[X6,W7,UXTW] ;
 STR X9,[X2]  |                      ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRHW-uxtw.t
$KIT_WRAP ./MP+addr-LDRHW-uxtw.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRHW-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSBW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSBW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSBW-base

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1            ;
 MOV X9,#1    | LDR X0,[X2]   ;
 STRB W9,[X1] | EOR X7,X0,X0  ;
 DMB ST       | ADD X8,X6,X7  ;
 STR X9,[X2]  | LDRSB W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSBW-base.t
$KIT_WRAP ./MP+addr-LDRSBW-base.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSBW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSBW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSBW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSBW-post

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1               ;
 MOV X9,#1    | LDR X0,[X2]      ;
 STRB W9,[X1] | EOR X7,X0,X0     ;
 DMB ST       | ADD X8,X6,X7     ;
 STR X9,[X2]  | LDRSB W5,[X8],#0 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSBW-post.t
$KIT_WRAP ./MP+addr-LDRSBW-post.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSBW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSBW-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSBW-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSBW-reg

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1               ;
 MOV X9,#1    | LDR X0,[X2]      ;
 STRB W9,[X1] | EOR X7,X0,X0     ;
 DMB ST       | LDRSB W5,[X6,X7] ;
 STR X9,[X2]  |                  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSBW-reg.t
$KIT_WRAP ./MP+addr-LDRSBW-reg.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSBW-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSBX-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSBX-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSBX-base

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1            ;
 MOV X9,#1    | LDR X0,[X2]   ;
 STRB W9,[X1] | EOR X7,X0,X0  ;
 DMB ST       | ADD X8,X6,X7  ;
 STR X9,[X2]  | LDRSB X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSBX-base.t
$KIT_WRAP ./MP+addr-LDRSBX-base.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSBX-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSBX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSBX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSBX-post

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1               ;
 MOV X9,#1    | LDR X0,[X2]      ;
 STRB W9,[X1] | EOR X7,X0,X0     ;
 DMB ST       | ADD X8,X6,X7     ;
 STR X9,[X2]  | LDRSB X5,[X8],#0 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSBX-post.t
$KIT_WRAP ./MP+addr-LDRSBX-post.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSBX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSBX-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSBX-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSBX-reg

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1               ;
 MOV X9,#1    | LDR X0,[X2]      ;
 STRB W9,[X1] | EOR X7,X0,X0     ;
 DMB ST       | LDRSB X5,[X6,X7] ;
 STR X9,[X2]  |                  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSBX-reg.t
$KIT_WRAP ./MP+addr-LDRSBX-reg.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSBX-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSHW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSHW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSHW-base

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1            ;
 MOV X9,#1    | LDR X0,[X2]   ;
 STRH W9,[X1] | EOR X7,X0,X0  ;
 DMB ST       | ADD X8,X6,X7  ;
 STR X9,[X2]  | LDRSH W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSHW-base.t
$KIT_WRAP ./MP+addr-LDRSHW-base.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSHW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSHW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSHW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSHW-post

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1               ;
 MOV X9,#1    | LDR X0,[X2]      ;
 STRH W9,[X1] | EOR X7,X0,X0     ;
 DMB ST       | ADD X8,X6,X7     ;
 STR X9,[X2]  | LDRSH W5,[X8],#0 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSHW-post.t
$KIT_WRAP ./MP+addr-LDRSHW-post.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSHW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSHW-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSHW-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSHW-reg

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1               ;
 MOV X9,#1    | LDR X0,[X2]      ;
 STRH W9,[X1] | EOR X7,X0,X0     ;
 DMB ST       | LDRSH W5,[X6,X7] ;
 STR X9,[X2]  |                  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSHW-reg.t
$KIT_WRAP ./MP+addr-LDRSHW-reg.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSHW-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSHX-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSHX-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSHX-base

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1            ;
 MOV X9,#1    | LDR X0,[X2]   ;
 STRH W9,[X1] | EOR X7,X0,X0  ;
 DMB ST       | ADD X8,X6,X7  ;
 STR X9,[X2]  | LDRSH X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSHX-base.t
$KIT_WRAP ./MP+addr-LDRSHX-base.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSHX-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSHX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSHX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSHX-post

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1               ;
 MOV X9,#1    | LDR X0,[X2]      ;
 STRH W9,[X1] | EOR X7,X0,X0     ;
 DMB ST       | ADD X8,X6,X7     ;
 STR X9,[X2]  | LDRSH X5,[X8],#0 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSHX-post.t
$KIT_WRAP ./MP+addr-LDRSHX-post.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSHX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSHX-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSHX-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSHX-reg

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1               ;
 MOV X9,#1    | LDR X0,[X2]      ;
 STRH W9,[X1] | EOR X7,X0,X0     ;
 DMB ST       | LDRSH X5,[X6,X7] ;
 STR X9,[X2]  |                  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSHX-reg.t
$KIT_WRAP ./MP+addr-LDRSHX-reg.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSHX-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSWX-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSWX-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSWX-base

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1            ;
 MOV X9,#1   | LDR X0,[X2]   ;
 STR W9,[X1] | EOR X7,X0,X0  ;
 DMB ST      | ADD X8,X6,X7  ;
 STR X9,[X2] | LDRSW X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSWX-base.t
$KIT_WRAP ./MP+addr-LDRSWX-base.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSWX-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSWX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSWX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSWX-post

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDR X0,[X2]      ;
 STR W9,[X1] | EOR X7,X0,X0     ;
 DMB ST      | ADD X8,X6,X7     ;
 STR X9,[X2] | LDRSW X5,[X8],#0 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSWX-post.t
$KIT_WRAP ./MP+addr-LDRSWX-post.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSWX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRSWX-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRSWX-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRSWX-reg

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDR X0,[X2]      ;
 STR W9,[X1] | EOR X7,X0,X0     ;
 DMB ST      | LDRSW X5,[X6,X7] ;
 STR X9,[X2] |                  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRSWX-reg.t
$KIT_WRAP ./MP+addr-LDRSWX-reg.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRSWX-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRW-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRW-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRW-base

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1           ;
 MOV X9,#1   | LDR X0,[X2]  ;
 STR W9,[X1] | EOR X7,X0,X0 ;
 DMB ST      | ADD X8,X6,X7 ;
 STR X9,[X2] | LDR W5,[X8]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRW-base.t
$KIT_WRAP ./MP+addr-LDRW-base.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRW-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRW-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRW-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRW-lsl

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1                    ;
 MOV X9,#1   | LDR X0,[X2]           ;
 STR W9,[X1] | EOR X7,X0,X0          ;
 DMB ST      | LDR W5,[X6,X7,LSL #2] ;
 STR X9,[X2] |                       ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRW-lsl.t
$KIT_WRAP ./MP+addr-LDRW-lsl.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRW-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRW-post

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR W9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | ADD X8,X6,X7   ;
 STR X9,[X2] | LDR W5,[X8],#0 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRW-post.t
$KIT_WRAP ./MP+addr-LDRW-post.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRW-pre

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR W9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | ADD X8,X6,X7    ;
 STR X9,[X2] | LDR W5,[X8,#0]! ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRW-pre.t
$KIT_WRAP ./MP+addr-LDRW-pre.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRW-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRW-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRW-reg

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR W9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | LDR W5,[X6,X7] ;
 STR X9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRW-reg.t
$KIT_WRAP ./MP+addr-LDRW-reg.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRW-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRW-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRW-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRW-sxtw

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1                  ;
 MOV X9,#1   | LDR X0,[X2]         ;
 STR W9,[X1] | EOR X7,X0,X0        ;
 DMB ST      | LDR W5,[X6,W7,SXTW] ;
 STR X9,[X2] |                     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRW-sxtw.t
$KIT_WRAP ./MP+addr-LDRW-sxtw.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRW-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRW-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRW-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRW-uxtw

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1                  ;
 MOV X9,#1   | LDR X0,[X2]         ;
 STR W9,[X1] | EOR X7,X0,X0        ;
 DMB ST      | LDR W5,[X6,W7,UXTW] ;
 STR X9,[X2] |                     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRW-uxtw.t
$KIT_WRAP ./MP+addr-LDRW-uxtw.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRW-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRX-base.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRX-base.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRX-base

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1           ;
 MOV X9,#1   | LDR X0,[X2]  ;
 STR X9,[X1] | EOR X7,X0,X0 ;
 DMB ST      | ADD X8,X6,X7 ;
 STR X9,[X2] | LDR X5,[X8]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRX-base.t
$KIT_WRAP ./MP+addr-LDRX-base.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRX-base.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRX-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRX-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRX-lsl

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1                    ;
 MOV X9,#1   | LDR X0,[X2]           ;
 STR X9,[X1] | EOR X7,X0,X0          ;
 DMB ST      | LDR X5,[X6,X7,LSL #3] ;
 STR X9,[X2] |                       ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRX-lsl.t
$KIT_WRAP ./MP+addr-LDRX-lsl.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRX-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRX-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | ADD X8,X6,X7   ;
 STR X9,[X2] | LDR X5,[X8],#0 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRX-post.t
$KIT_WRAP ./MP+addr-LDRX-post.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRX-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRX-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRX-pre

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | ADD X8,X6,X7    ;
 STR X9,[X2] | LDR X5,[X8,#0]! ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRX-pre.t
$KIT_WRAP ./MP+addr-LDRX-pre.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRX-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRX-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRX-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRX-reg

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | LDR X5,[X6,X7] ;
 STR X9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRX-reg.t
$KIT_WRAP ./MP+addr-LDRX-reg.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRX-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRX-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRX-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRX-sxtw

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1                  ;
 MOV X9,#1   | LDR X0,[X2]         ;
 STR X9,[X1] | EOR X7,X0,X0        ;
 DMB ST      | LDR X5,[X6,W7,SXTW] ;
 STR X9,[X2] |                     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRX-sxtw.t
$KIT_WRAP ./MP+addr-LDRX-sxtw.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRX-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDRX-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDRX-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDRX-uxtw

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1                  ;
 MOV X9,#1   | LDR X0,[X2]         ;
 STR X9,[X1] | EOR X7,X0,X0        ;
 DMB ST      | LDR X5,[X6,W7,UXTW] ;
 STR X9,[X2] |                     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDRX-uxtw.t
$KIT_WRAP ./MP+addr-LDRX-uxtw.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDRX-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDSETX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDSETX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDSETX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDR X0,[X2]      ;
 STR X9,[X1] | EOR X7,X0,X0     ;
 DMB ST      | ADD X8,X6,X7     ;
 STR X9,[X2] | LDSET X9,X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDSETX.t
$KIT_WRAP ./MP+addr-LDSETX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDSETX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDSMAXX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDSMAXX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDSMAXX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | ADD X8,X6,X7      ;
 STR X9,[X2] | LDSMAX X9,X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDSMAXX.t
$KIT_WRAP ./MP+addr-LDSMAXX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDSMAXX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDSMINX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDSMINX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDSMINX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | ADD X8,X6,X7      ;
 STR X9,[X2] | LDSMIN X9,X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDSMINX.t
$KIT_WRAP ./MP+addr-LDSMINX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDSMINX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDUMAXX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDUMAXX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDUMAXX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | ADD X8,X6,X7      ;
 STR X9,[X2] | LDUMAX X9,X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDUMAXX.t
$KIT_WRAP ./MP+addr-LDUMAXX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDUMAXX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDUMINX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDUMINX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDUMINX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | ADD X8,X6,X7      ;
 STR X9,[X2] | LDUMIN X9,X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDUMINX.t
$KIT_WRAP ./MP+addr-LDUMINX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDUMINX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDURW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDURW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDURW

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1            ;
 MOV X9,#1   | LDR X0,[X2]   ;
 STR W9,[X1] | EOR X7,X0,X0  ;
 DMB ST      | ADD X8,X6,X7  ;
 STR X9,[X2] | LDUR X5, [X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDURW.t
$KIT_WRAP ./MP+addr-LDURW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDURW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDURX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDURX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDURX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1            ;
 MOV X9,#1   | LDR X0,[X2]   ;
 STR X9,[X1] | EOR X7,X0,X0  ;
 DMB ST      | ADD X8,X6,X7  ;
 STR X9,[X2] | LDUR X5, [X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDURX.t
$KIT_WRAP ./MP+addr-LDURX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDURX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDXP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDXP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDXP

{
 int64_t x[2]={0,0};
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | ADD X8,X6,X7    ;
 STR X9,[X2] | LDXP X5,X4,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDXP.t
$KIT_WRAP ./MP+addr-LDXP.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDXP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDXRBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDXRBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDXRBW

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1            ;
 MOV X9,#1    | LDR X0,[X2]   ;
 STRB W9,[X1] | EOR X7,X0,X0  ;
 DMB ST       | ADD X8,X6,X7  ;
 STR X9,[X2]  | LDXRB W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDXRBW.t
$KIT_WRAP ./MP+addr-LDXRBW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDXRBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDXRHW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDXRHW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDXRHW

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0           | P1            ;
 MOV X9,#1    | LDR X0,[X2]   ;
 STRH W9,[X1] | EOR X7,X0,X0  ;
 DMB ST       | ADD X8,X6,X7  ;
 STR X9,[X2]  | LDXRH W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDXRHW.t
$KIT_WRAP ./MP+addr-LDXRHW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDXRHW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDXRW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDXRW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDXRW

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1           ;
 MOV X9,#1   | LDR X0,[X2]  ;
 STR W9,[X1] | EOR X7,X0,X0 ;
 DMB ST      | ADD X8,X6,X7 ;
 STR X9,[X2] | LDXR W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDXRW.t
$KIT_WRAP ./MP+addr-LDXRW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDXRW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-LDXRX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-LDXRX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-LDXRX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0;
}
 P0          | P1           ;
 MOV X9,#1   | LDR X0,[X2]  ;
 STR X9,[X1] | EOR X7,X0,X0 ;
 DMB ST      | ADD X8,X6,X7 ;
 STR X9,[X2] | LDXR X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-LDXRX.t
$KIT_WRAP ./MP+addr-LDXRX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-LDXRX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-SWPAX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-SWPAX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-SWPAX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | ADD X8,X6,X7    ;
 STR X9,[X2] | SWPA X9,X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-SWPAX.t
$KIT_WRAP ./MP+addr-SWPAX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-SWPAX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-SWPBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-SWPBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-SWPBW

{
 int8_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0           | P1              ;
 MOV X9,#1    | LDR X0,[X2]     ;
 STRB W9,[X1] | EOR X7,X0,X0    ;
 DMB ST       | ADD X8,X6,X7    ;
 STR X9,[X2]  | SWPB W9,W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-SWPBW.t
$KIT_WRAP ./MP+addr-SWPBW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-SWPBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-SWPHW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-SWPHW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-SWPHW

{
 int16_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0           | P1              ;
 MOV X9,#1    | LDR X0,[X2]     ;
 STRH W9,[X1] | EOR X7,X0,X0    ;
 DMB ST       | ADD X8,X6,X7    ;
 STR X9,[X2]  | SWPH W9,W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-SWPHW.t
$KIT_WRAP ./MP+addr-SWPHW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-SWPHW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-SWPW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-SWPW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-SWPW

{
 int32_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR W9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | ADD X8,X6,X7   ;
 STR X9,[X2] | SWP W9,W5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-SWPW.t
$KIT_WRAP ./MP+addr-SWPW.exe -q $LITMUSOPTS || echo "KIT: MP+addr-SWPW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+addr-SWPX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+addr-SWPX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+addr-SWPX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | ADD X8,X6,X7   ;
 STR X9,[X2] | SWP X9,X5,[X8] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+addr-SWPX.t
$KIT_WRAP ./MP+addr-SWPX.exe -q $LITMUSOPTS || echo "KIT: MP+addr-SWPX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ADD-imm.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ADD-imm.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ADD-imm

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ADD X8,X0,#1   ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ADD-imm.t
$KIT_WRAP ./MP+alu-ADD-imm.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ADD-imm.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ADD-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ADD-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ADD-lsl

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                   ;
 MOV X9,#1   | LDR X0,[X2]          ;
 STR X9,[X1] | ADD X8,X10,X0,LSL #2 ;
 DMB ST      | EOR X7,X8,X8         ;
 STR X9,[X2] | LDR X5,[X6,X7]       ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ADD-lsl.t
$KIT_WRAP ./MP+alu-ADD-lsl.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ADD-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ADD-reg1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ADD-reg1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ADD-reg1

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ADD X8,X0,X10  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ADD-reg1.t
$KIT_WRAP ./MP+alu-ADD-reg1.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ADD-reg1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ADD-reg2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ADD-reg2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ADD-reg2

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ADD X8,X10,X0  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ADD-reg2.t
$KIT_WRAP ./MP+alu-ADD-reg2.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ADD-reg2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ADD-sxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ADD-sxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ADD-sxtw

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | ADD X8,X10,W0,SXTW ;
 DMB ST      | EOR X7,X8,X8       ;
 STR X9,[X2] | LDR X5,[X6,X7]     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ADD-sxtw.t
$KIT_WRAP ./MP+alu-ADD-sxtw.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ADD-sxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ADD-uxtw.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ADD-uxtw.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ADD-uxtw

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | ADD X8,X10,W0,UXTW ;
 DMB ST      | EOR X7,X8,X8       ;
 STR X9,[X2] | LDR X5,[X6,X7]     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ADD-uxtw.t
$KIT_WRAP ./MP+alu-ADD-uxtw.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ADD-uxtw.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ADDS.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ADDS.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ADDS

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ADDS X8,X0,#1  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ADDS.t
$KIT_WRAP ./MP+alu-ADDS.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ADDS.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-AND-imm.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-AND-imm.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-AND-imm

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | AND X8,X0,#1   ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-AND-imm.t
$KIT_WRAP ./MP+alu-AND-imm.exe -q $LITMUSOPTS || echo "KIT: MP+alu-AND-imm.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-AND-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-AND-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-AND-reg

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | AND X8,X11,X0  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-AND-reg.t
$KIT_WRAP ./MP+alu-AND-reg.exe -q $LITMUSOPTS || echo "KIT: MP+alu-AND-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ANDS.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ANDS.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ANDS

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ANDS X8,X0,#1  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ANDS.t
$KIT_WRAP ./MP+alu-ANDS.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ANDS.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ASR-imm.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ASR-imm.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ASR-imm

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ASR X8,X0,#1   ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ASR-imm.t
$KIT_WRAP ./MP+alu-ASR-imm.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ASR-imm.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ASRV.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ASRV.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ASRV

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ASR X8,X0,X10  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ASRV.t
$KIT_WRAP ./MP+alu-ASRV.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ASRV.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-BIC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-BIC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-BIC

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | BIC X8,X10,X0  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-BIC.t
$KIT_WRAP ./MP+alu-BIC.exe -q $LITMUSOPTS || echo "KIT: MP+alu-BIC.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-BICS.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-BICS.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-BICS

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | BICS X8,X0,X10 ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-BICS.t
$KIT_WRAP ./MP+alu-BICS.exe -q $LITMUSOPTS || echo "KIT: MP+alu-BICS.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-EON.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-EON.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-EON

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | EOR X8,X10,X0  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-EON.t
$KIT_WRAP ./MP+alu-EON.exe -q $LITMUSOPTS || echo "KIT: MP+alu-EON.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-EOR-imm.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-EOR-imm.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-EOR-imm

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | EOR X8,X0,#1   ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-EOR-imm.t
$KIT_WRAP ./MP+alu-EOR-imm.exe -q $LITMUSOPTS || echo "KIT: MP+alu-EOR-imm.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-EOR-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-EOR-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-EOR-reg

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | EOR X8,X10,X0  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-EOR-reg.t
$KIT_WRAP ./MP+alu-EOR-reg.exe -q $LITMUSOPTS || echo "KIT: MP+alu-EOR-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-EOR-self.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-EOR-self.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-EOR-self

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | EOR X8,X0,X0   ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-EOR-self.t
$KIT_WRAP ./MP+alu-EOR-self.exe -q $LITMUSOPTS || echo "KIT: MP+alu-EOR-self.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-EXTR-1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-EXTR-1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-EXTR-1

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EXTR X8,X0,X10,#4 ;
 DMB ST      | EOR X7,X8,X8      ;
 STR X9,[X2] | LDR X5,[X6,X7]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-EXTR-1.t
$KIT_WRAP ./MP+alu-EXTR-1.exe -q $LITMUSOPTS || echo "KIT: MP+alu-EXTR-1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-EXTR-2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-EXTR-2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-EXTR-2

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EXTR X8,X10,X0,#4 ;
 DMB ST      | EOR X7,X8,X8      ;
 STR X9,[X2] | LDR X5,[X6,X7]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-EXTR-2.t
$KIT_WRAP ./MP+alu-EXTR-2.exe -q $LITMUSOPTS || echo "KIT: MP+alu-EXTR-2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-LSL-imm.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-LSL-imm.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-LSL-imm

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | LSL X8,X0,#1   ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-LSL-imm.t
$KIT_WRAP ./MP+alu-LSL-imm.exe -q $LITMUSOPTS || echo "KIT: MP+alu-LSL-imm.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-LSLV-amount.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-LSLV-amount.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-LSLV-amount

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | LSL X8,X11,X0  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-LSLV-amount.t
$KIT_WRAP ./MP+alu-LSLV-amount.exe -q $LITMUSOPTS || echo "KIT: MP+alu-LSLV-amount.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-LSLV.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-LSLV.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-LSLV

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | LSL X8,X0,X10  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-LSLV.t
$KIT_WRAP ./MP+alu-LSLV.exe -q $LITMUSOPTS || echo "KIT: MP+alu-LSLV.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-LSR-imm.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-LSR-imm.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-LSR-imm

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | LSR X8,X0,#1   ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-LSR-imm.t
$KIT_WRAP ./MP+alu-LSR-imm.exe -q $LITMUSOPTS || echo "KIT: MP+alu-LSR-imm.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-LSRV.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-LSRV.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-LSRV

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | LSR X8,X0,X10  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-LSRV.t
$KIT_WRAP ./MP+alu-LSRV.exe -q $LITMUSOPTS || echo "KIT: MP+alu-LSRV.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-MADD-1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-MADD-1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-MADD-1

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | MADD X8,X0,X11,X10 ;
 DMB ST      | EOR X7,X8,X8       ;
 STR X9,[X2] | LDR X5,[X6,X7]     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-MADD-1.t
$KIT_WRAP ./MP+alu-MADD-1.exe -q $LITMUSOPTS || echo "KIT: MP+alu-MADD-1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-MADD-acc.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-MADD-acc.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-MADD-acc

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | MADD X8,X10,X11,X0 ;
 DMB ST      | EOR X7,X8,X8       ;
 STR X9,[X2] | LDR X5,[X6,X7]     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-MADD-acc.t
$KIT_WRAP ./MP+alu-MADD-acc.exe -q $LITMUSOPTS || echo "KIT: MP+alu-MADD-acc.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-MNEG.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-MNEG.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-MNEG

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | MNEG X8,X11,X0 ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-MNEG.t
$KIT_WRAP ./MP+alu-MNEG.exe -q $LITMUSOPTS || echo "KIT: MP+alu-MNEG.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-MOV-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-MOV-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-MOV-reg

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | MOV X8,X0      ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-MOV-reg.t
$KIT_WRAP ./MP+alu-MOV-reg.exe -q $LITMUSOPTS || echo "KIT: MP+alu-MOV-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-MOVK-dst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-MOVK-dst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-MOVK-dst

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                  ;
 MOV X9,#1   | LDR X0,[X2]         ;
 STR X9,[X1] | MOVK X0,#0,,LSL #16 ;
 DMB ST      | EOR X7,X0,X0        ;
 STR X9,[X2] | LDR X5,[X6,X7]      ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-MOVK-dst.t
$KIT_WRAP ./MP+alu-MOVK-dst.exe -q $LITMUSOPTS || echo "KIT: MP+alu-MOVK-dst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-MSUB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-MSUB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-MSUB

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | MSUB X8,X0,X11,X10 ;
 DMB ST      | EOR X7,X8,X8       ;
 STR X9,[X2] | LDR X5,[X6,X7]     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-MSUB.t
$KIT_WRAP ./MP+alu-MSUB.exe -q $LITMUSOPTS || echo "KIT: MP+alu-MSUB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-MUL.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-MUL.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-MUL

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | MUL X8,X0,X11  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-MUL.t
$KIT_WRAP ./MP+alu-MUL.exe -q $LITMUSOPTS || echo "KIT: MP+alu-MUL.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-MVN.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-MVN.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-MVN

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | MVN X8,X0      ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-MVN.t
$KIT_WRAP ./MP+alu-MVN.exe -q $LITMUSOPTS || echo "KIT: MP+alu-MVN.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-NEG.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-NEG.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-NEG

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | NEG X8,X0      ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-NEG.t
$KIT_WRAP ./MP+alu-NEG.exe -q $LITMUSOPTS || echo "KIT: MP+alu-NEG.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ORN.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ORN.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ORN

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ORN X8,X10,X0  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ORN.t
$KIT_WRAP ./MP+alu-ORN.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ORN.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ORR-imm.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ORR-imm.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ORR-imm

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ORR X8,X0,#2   ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ORR-imm.t
$KIT_WRAP ./MP+alu-ORR-imm.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ORR-imm.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ORR-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ORR-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ORR-reg

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ORR X8,X10,X0  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ORR-reg.t
$KIT_WRAP ./MP+alu-ORR-reg.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ORR-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-RBIT.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-RBIT.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-RBIT

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | RBIT X8,X0     ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-RBIT.t
$KIT_WRAP ./MP+alu-RBIT.exe -q $LITMUSOPTS || echo "KIT: MP+alu-RBIT.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-REV.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-REV.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-REV

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | REV X8,X0      ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-REV.t
$KIT_WRAP ./MP+alu-REV.exe -q $LITMUSOPTS || echo "KIT: MP+alu-REV.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-REV16.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-REV16.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-REV16

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | REV16 X8,X0    ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-REV16.t
$KIT_WRAP ./MP+alu-REV16.exe -q $LITMUSOPTS || echo "KIT: MP+alu-REV16.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-REV32.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-REV32.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-REV32

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | REV32 X8,X0    ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-REV32.t
$KIT_WRAP ./MP+alu-REV32.exe -q $LITMUSOPTS || echo "KIT: MP+alu-REV32.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-ROR-imm.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-ROR-imm.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-ROR-imm

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ROR X8,X0,#4   ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-ROR-imm.t
$KIT_WRAP ./MP+alu-ROR-imm.exe -q $LITMUSOPTS || echo "KIT: MP+alu-ROR-imm.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-RORV.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-RORV.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-RORV

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ROR X8,X11,X0  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-RORV.t
$KIT_WRAP ./MP+alu-RORV.exe -q $LITMUSOPTS || echo "KIT: MP+alu-RORV.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-SMADDL.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-SMADDL.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-SMADDL

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                   ;
 MOV X9,#1   | LDR X0,[X2]          ;
 STR X9,[X1] | SMADDL X8,W0,W11,X10 ;
 DMB ST      | EOR X7,X8,X8         ;
 STR X9,[X2] | LDR X5,[X6,X7]       ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-SMADDL.t
$KIT_WRAP ./MP+alu-SMADDL.exe -q $LITMUSOPTS || echo "KIT: MP+alu-SMADDL.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-SMSUBL.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-SMSUBL.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-SMSUBL

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                   ;
 MOV X9,#1   | LDR X0,[X2]          ;
 STR X9,[X1] | SMSUBL X8,W0,W11,X10 ;
 DMB ST      | EOR X7,X8,X8         ;
 STR X9,[X2] | LDR X5,[X6,X7]       ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-SMSUBL.t
$KIT_WRAP ./MP+alu-SMSUBL.exe -q $LITMUSOPTS || echo "KIT: MP+alu-SMSUBL.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-SMULL.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-SMULL.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-SMULL

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | SMULL X8,W0,W11 ;
 DMB ST      | EOR X7,X8,X8    ;
 STR X9,[X2] | LDR X5,[X6,X7]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-SMULL.t
$KIT_WRAP ./MP+alu-SMULL.exe -q $LITMUSOPTS || echo "KIT: MP+alu-SMULL.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-SUB-imm.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-SUB-imm.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-SUB-imm

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | SUB X8,X0,#1   ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-SUB-imm.t
$KIT_WRAP ./MP+alu-SUB-imm.exe -q $LITMUSOPTS || echo "KIT: MP+alu-SUB-imm.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-SUB-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-SUB-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-SUB-reg

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | SUB X8,X10,X0  ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-SUB-reg.t
$KIT_WRAP ./MP+alu-SUB-reg.exe -q $LITMUSOPTS || echo "KIT: MP+alu-SUB-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-SUBS.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-SUBS.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-SUBS

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | SUBS X8,X0,X10 ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-SUBS.t
$KIT_WRAP ./MP+alu-SUBS.exe -q $LITMUSOPTS || echo "KIT: MP+alu-SUBS.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-SXTW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-SXTW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-SXTW

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | SXTW X8,W0     ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-SXTW.t
$KIT_WRAP ./MP+alu-SXTW.exe -q $LITMUSOPTS || echo "KIT: MP+alu-SXTW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-UMADDL.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-UMADDL.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-UMADDL

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                   ;
 MOV X9,#1   | LDR X0,[X2]          ;
 STR X9,[X1] | UMADDL X8,W11,W0,X10 ;
 DMB ST      | EOR X7,X8,X8         ;
 STR X9,[X2] | LDR X5,[X6,X7]       ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-UMADDL.t
$KIT_WRAP ./MP+alu-UMADDL.exe -q $LITMUSOPTS || echo "KIT: MP+alu-UMADDL.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-UMSUBL.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-UMSUBL.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-UMSUBL

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                   ;
 MOV X9,#1   | LDR X0,[X2]          ;
 STR X9,[X1] | UMSUBL X8,W11,W10,X0 ;
 DMB ST      | EOR X7,X8,X8         ;
 STR X9,[X2] | LDR X5,[X6,X7]       ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-UMSUBL.t
$KIT_WRAP ./MP+alu-UMSUBL.exe -q $LITMUSOPTS || echo "KIT: MP+alu-UMSUBL.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-UMULL.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-UMULL.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-UMULL

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | UMULL X8,W11,W0 ;
 DMB ST      | EOR X7,X8,X8    ;
 STR X9,[X2] | LDR X5,[X6,X7]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-UMULL.t
$KIT_WRAP ./MP+alu-UMULL.exe -q $LITMUSOPTS || echo "KIT: MP+alu-UMULL.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-W-ADD.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-W-ADD.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-W-ADD

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | ADD W8,W0,#1   ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-W-ADD.t
$KIT_WRAP ./MP+alu-W-ADD.exe -q $LITMUSOPTS || echo "KIT: MP+alu-W-ADD.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-W-EOR.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-W-EOR.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-W-EOR

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | EOR W8,W0,W0   ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-W-EOR.t
$KIT_WRAP ./MP+alu-W-EOR.exe -q $LITMUSOPTS || echo "KIT: MP+alu-W-EOR.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-none-MOVN.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-none-MOVN.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-none-MOVN

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | MOVN X8,#0     ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-none-MOVN.t
$KIT_WRAP ./MP+alu-none-MOVN.exe -q $LITMUSOPTS || echo "KIT: MP+alu-none-MOVN.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-none-MOVZ-lsl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-none-MOVZ-lsl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-none-MOVZ-lsl

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1                  ;
 MOV X9,#1   | LDR X0,[X2]         ;
 STR X9,[X1] | MOVZ X8,#1,,LSL #16 ;
 DMB ST      | EOR X7,X8,X8        ;
 STR X9,[X2] | LDR X5,[X6,X7]      ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-none-MOVZ-lsl.t
$KIT_WRAP ./MP+alu-none-MOVZ-lsl.exe -q $LITMUSOPTS || echo "KIT: MP+alu-none-MOVZ-lsl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-none-MOVZ.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-none-MOVZ.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-none-MOVZ

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | MOV X8,#0      ;
 DMB ST      | EOR X7,X8,X8   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-none-MOVZ.t
$KIT_WRAP ./MP+alu-none-MOVZ.exe -q $LITMUSOPTS || echo "KIT: MP+alu-none-MOVZ.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+alu-none-kill.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+alu-none-kill.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+alu-none-kill

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=1;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | MOV X8,X0      ;
 DMB ST      | MOV X8,#0      ;
 STR X9,[X2] | EOR X7,X8,X8   ;
             | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+alu-none-kill.t
$KIT_WRAP ./MP+alu-none-kill.exe -q $LITMUSOPTS || echo "KIT: MP+alu-none-kill.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+cas-rs-fail.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+cas-rs-fail.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+cas-rs-fail

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X9=0; int64_t 1:X10=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | EOR X10,X0,X0   ;
 DMB ST      | ADD X10,X10,#1  ;
 STR X9,[X2] | CAS X10,X9,[X3] ;
             | EOR X7,X10,X10  ;
             | LDR X5,[X6,X7]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+cas-rs-fail.t
$KIT_WRAP ./MP+cas-rs-fail.exe -q $LITMUSOPTS || echo "KIT: MP+cas-rs-fail.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+cas-rs-ok.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+cas-rs-ok.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+cas-rs-ok

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X9=0; int64_t 1:X10=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | EOR X10,X0,X0   ;
 DMB ST      | CAS X10,X9,[X3] ;
 STR X9,[X2] | EOR X7,X10,X10  ;
             | LDR X5,[X6,X7]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+cas-rs-ok.t
$KIT_WRAP ./MP+cas-rs-ok.exe -q $LITMUSOPTS || echo "KIT: MP+cas-rs-ok.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+ctrl-CBNZ-X.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+ctrl-CBNZ-X.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+ctrl-CBNZ-X

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X10=0;
}
 P0          | P1           ;
 MOV X9,#1   | LDR X0,[X2]  ;
 STR X9,[X1] | CBNZ X0,LC00 ;
 DMB ST      | LC00:        ;
 STR X9,[X2] | LDR X5,[X6]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+ctrl-CBNZ-X.t
$KIT_WRAP ./MP+ctrl-CBNZ-X.exe -q $LITMUSOPTS || echo "KIT: MP+ctrl-CBNZ-X.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+ctrl-CMP-BEQ.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+ctrl-CMP-BEQ.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+ctrl-CMP-BEQ

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X10=0;
}
 P0          | P1          ;
 MOV X9,#1   | LDR X0,[X2] ;
 STR X9,[X1] | CMP X0,#1   ;
 DMB ST      | B.EQ LC00   ;
 STR X9,[X2] | LC00:       ;
             | LDR X5,[X6] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+ctrl-CMP-BEQ.t
$KIT_WRAP ./MP+ctrl-CMP-BEQ.exe -q $LITMUSOPTS || echo "KIT: MP+ctrl-CMP-BEQ.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+ctrl-TBZ-X.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+ctrl-TBZ-X.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+ctrl-TBZ-X

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X10=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | TBZ X0,#0,LC00 ;
 DMB ST      | LC00:          ;
 STR X9,[X2] | LDR X5,[X6]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+ctrl-TBZ-X.t
$KIT_WRAP ./MP+ctrl-TBZ-X.exe -q $LITMUSOPTS || echo "KIT: MP+ctrl-TBZ-X.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+ctrlisb-CBNZ-X.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+ctrlisb-CBNZ-X.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+ctrlisb-CBNZ-X

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X10=0;
}
 P0          | P1           ;
 MOV X9,#1   | LDR X0,[X2]  ;
 STR X9,[X1] | CBNZ X0,LC00 ;
 DMB ST      | LC00:        ;
 STR X9,[X2] | ISB          ;
             | LDR X5,[X6]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+ctrlisb-CBNZ-X.t
$KIT_WRAP ./MP+ctrlisb-CBNZ-X.exe -q $LITMUSOPTS || echo "KIT: MP+ctrlisb-CBNZ-X.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+ctrlisb-CMP-BEQ.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+ctrlisb-CMP-BEQ.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+ctrlisb-CMP-BEQ

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X10=0;
}
 P0          | P1          ;
 MOV X9,#1   | LDR X0,[X2] ;
 STR X9,[X1] | CMP X0,#1   ;
 DMB ST      | B.EQ LC00   ;
 STR X9,[X2] | LC00:       ;
             | ISB         ;
             | LDR X5,[X6] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+ctrlisb-CMP-BEQ.t
$KIT_WRAP ./MP+ctrlisb-CMP-BEQ.exe -q $LITMUSOPTS || echo "KIT: MP+ctrlisb-CMP-BEQ.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+ctrlisb-TBZ-X.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+ctrlisb-TBZ-X.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+ctrlisb-TBZ-X

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X10=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | TBZ X0,#0,LC00 ;
 DMB ST      | LC00:          ;
 STR X9,[X2] | ISB            ;
             | LDR X5,[X6]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+ctrlisb-TBZ-X.t
$KIT_WRAP ./MP+ctrlisb-TBZ-X.exe -q $LITMUSOPTS || echo "KIT: MP+ctrlisb-TBZ-X.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CINC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CINC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CINC

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | CMP X10,#0      ;
 STR X9,[X2] | CINC X8,X7,EQ   ;
             | EOR X12,X8,X8   ;
             | LDR X5,[X6,X12] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CINC.t
$KIT_WRAP ./MP+pick-CINC.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CINC.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSEL-src1-sel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSEL-src1-sel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSEL-src1-sel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | CMP X10,#0        ;
 STR X9,[X2] | CSEL X8,X7,X11,EQ ;
             | EOR X12,X8,X8     ;
             | LDR X5,[X6,X12]   ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSEL-src1-sel.t
$KIT_WRAP ./MP+pick-CSEL-src1-sel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSEL-src1-sel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSEL-src1-unsel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSEL-src1-unsel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSEL-src1-unsel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | CMP X10,#0        ;
 STR X9,[X2] | CSEL X8,X7,X11,NE ;
             | EOR X12,X8,X8     ;
             | LDR X5,[X6,X12]   ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSEL-src1-unsel.t
$KIT_WRAP ./MP+pick-CSEL-src1-unsel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSEL-src1-unsel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSEL-src2-sel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSEL-src2-sel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSEL-src2-sel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | CMP X10,#0        ;
 STR X9,[X2] | CSEL X8,X11,X7,NE ;
             | EOR X12,X8,X8     ;
             | LDR X5,[X6,X12]   ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSEL-src2-sel.t
$KIT_WRAP ./MP+pick-CSEL-src2-sel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSEL-src2-sel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSEL-src2-unsel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSEL-src2-unsel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSEL-src2-unsel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | CMP X10,#0        ;
 STR X9,[X2] | CSEL X8,X11,X7,EQ ;
             | EOR X12,X8,X8     ;
             | LDR X5,[X6,X12]   ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSEL-src2-unsel.t
$KIT_WRAP ./MP+pick-CSEL-src2-unsel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSEL-src2-unsel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSINC-src1-sel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSINC-src1-sel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSINC-src1-sel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | CMP X10,#0         ;
 STR X9,[X2] | CSINC X8,X7,X11,EQ ;
             | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSINC-src1-sel.t
$KIT_WRAP ./MP+pick-CSINC-src1-sel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSINC-src1-sel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSINC-src1-unsel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSINC-src1-unsel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSINC-src1-unsel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | CMP X10,#0         ;
 STR X9,[X2] | CSINC X8,X7,X11,NE ;
             | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSINC-src1-unsel.t
$KIT_WRAP ./MP+pick-CSINC-src1-unsel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSINC-src1-unsel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSINC-src2-sel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSINC-src2-sel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSINC-src2-sel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | CMP X10,#0         ;
 STR X9,[X2] | CSINC X8,X11,X7,NE ;
             | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSINC-src2-sel.t
$KIT_WRAP ./MP+pick-CSINC-src2-sel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSINC-src2-sel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSINC-src2-unsel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSINC-src2-unsel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSINC-src2-unsel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | CMP X10,#0         ;
 STR X9,[X2] | CSINC X8,X11,X7,EQ ;
             | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSINC-src2-unsel.t
$KIT_WRAP ./MP+pick-CSINC-src2-unsel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSINC-src2-unsel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSINV-src1-sel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSINV-src1-sel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSINV-src1-sel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | CMP X10,#0         ;
 STR X9,[X2] | CSINV X8,X7,X11,EQ ;
             | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSINV-src1-sel.t
$KIT_WRAP ./MP+pick-CSINV-src1-sel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSINV-src1-sel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSINV-src1-unsel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSINV-src1-unsel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSINV-src1-unsel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | CMP X10,#0         ;
 STR X9,[X2] | CSINV X8,X7,X11,NE ;
             | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSINV-src1-unsel.t
$KIT_WRAP ./MP+pick-CSINV-src1-unsel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSINV-src1-unsel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSINV-src2-sel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSINV-src2-sel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSINV-src2-sel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | CMP X10,#0         ;
 STR X9,[X2] | CSINV X8,X11,X7,NE ;
             | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSINV-src2-sel.t
$KIT_WRAP ./MP+pick-CSINV-src2-sel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSINV-src2-sel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSINV-src2-unsel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSINV-src2-unsel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSINV-src2-unsel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | CMP X10,#0         ;
 STR X9,[X2] | CSINV X8,X11,X7,EQ ;
             | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSINV-src2-unsel.t
$KIT_WRAP ./MP+pick-CSINV-src2-unsel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSINV-src2-unsel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSNEG-src1-sel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSNEG-src1-sel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSNEG-src1-sel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | CMP X10,#0         ;
 STR X9,[X2] | CSNEG X8,X7,X11,EQ ;
             | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSNEG-src1-sel.t
$KIT_WRAP ./MP+pick-CSNEG-src1-sel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSNEG-src1-sel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSNEG-src1-unsel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSNEG-src1-unsel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSNEG-src1-unsel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | CMP X10,#0         ;
 STR X9,[X2] | CSNEG X8,X7,X11,NE ;
             | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSNEG-src1-unsel.t
$KIT_WRAP ./MP+pick-CSNEG-src1-unsel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSNEG-src1-unsel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSNEG-src2-sel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSNEG-src2-sel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSNEG-src2-sel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | CMP X10,#0         ;
 STR X9,[X2] | CSNEG X8,X11,X7,NE ;
             | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSNEG-src2-sel.t
$KIT_WRAP ./MP+pick-CSNEG-src2-sel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSNEG-src2-sel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-CSNEG-src2-unsel.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-CSNEG-src2-unsel.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-CSNEG-src2-unsel

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | CMP X10,#0         ;
 STR X9,[X2] | CSNEG X8,X11,X7,EQ ;
             | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-CSNEG-src2-unsel.t
$KIT_WRAP ./MP+pick-CSNEG-src2-unsel.exe -q $LITMUSOPTS || echo "KIT: MP+pick-CSNEG-src2-unsel.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-cond-CSEL.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-cond-CSEL.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-cond-CSEL

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | CMP X0,#1          ;
 DMB ST      | CSEL X8,X10,X11,EQ ;
 STR X9,[X2] | EOR X12,X8,X8      ;
             | LDR X5,[X6,X12]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-cond-CSEL.t
$KIT_WRAP ./MP+pick-cond-CSEL.exe -q $LITMUSOPTS || echo "KIT: MP+pick-cond-CSEL.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-cond-CSET.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-cond-CSET.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-cond-CSET

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | CMP X0,#1       ;
 DMB ST      | CSET X8,EQ      ;
 STR X9,[X2] | EOR X12,X8,X8   ;
             | LDR X5,[X6,X12] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-cond-CSET.t
$KIT_WRAP ./MP+pick-cond-CSET.exe -q $LITMUSOPTS || echo "KIT: MP+pick-cond-CSET.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-cond-CSETM.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-cond-CSETM.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-cond-CSETM

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | CMP X0,#1       ;
 DMB ST      | CSETM X8,EQ     ;
 STR X9,[X2] | EOR X12,X8,X8   ;
             | LDR X5,[X6,X12] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-cond-CSETM.t
$KIT_WRAP ./MP+pick-cond-CSETM.exe -q $LITMUSOPTS || echo "KIT: MP+pick-cond-CSETM.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-cond-CSINC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-cond-CSINC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-cond-CSINC

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                  ;
 MOV X9,#1   | LDR X0,[X2]         ;
 STR X9,[X1] | CMP X0,#1           ;
 DMB ST      | CSINC X8,X10,X11,EQ ;
 STR X9,[X2] | EOR X12,X8,X8       ;
             | LDR X5,[X6,X12]     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-cond-CSINC.t
$KIT_WRAP ./MP+pick-cond-CSINC.exe -q $LITMUSOPTS || echo "KIT: MP+pick-cond-CSINC.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-cond-CSINV.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-cond-CSINV.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-cond-CSINV

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                  ;
 MOV X9,#1   | LDR X0,[X2]         ;
 STR X9,[X1] | CMP X0,#1           ;
 DMB ST      | CSINV X8,X10,X11,EQ ;
 STR X9,[X2] | EOR X12,X8,X8       ;
             | LDR X5,[X6,X12]     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-cond-CSINV.t
$KIT_WRAP ./MP+pick-cond-CSINV.exe -q $LITMUSOPTS || echo "KIT: MP+pick-cond-CSINV.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pick-cond-CSNEG.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+pick-cond-CSNEG.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pick-cond-CSNEG

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0; int64_t 1:X12=0;
}
 P0          | P1                  ;
 MOV X9,#1   | LDR X0,[X2]         ;
 STR X9,[X1] | CMP X0,#1           ;
 DMB ST      | CSNEG X8,X10,X11,EQ ;
 STR X9,[X2] | EOR X12,X8,X8       ;
             | LDR X5,[X6,X12]     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+pick-cond-CSNEG.t
$KIT_WRAP ./MP+pick-cond-CSNEG.exe -q $LITMUSOPTS || echo "KIT: MP+pick-cond-CSNEG.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-CASBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-CASBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-CASBW

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0           | P1               ;
 MOV X9,#1    | CASB W0,W10,[X2] ;
 STR X9,[X1]  | EOR X7,X0,X0     ;
 DMB ST       | LDR X5,[X6,X7]   ;
 STRB W9,[X2] |                  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-CASBW.t
$KIT_WRAP ./MP+src-CASBW.exe -q $LITMUSOPTS || echo "KIT: MP+src-CASBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-CASP-rs1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-CASP-rs1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-CASP-rs1

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; int64_t 1:X1=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0; int64_t 1:X11=0;
}
 P0          | P1                      ;
 MOV X9,#1   | CASP X0,X1,X10,X11,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0            ;
 DMB ST      | LDR X5,[X6,X7]          ;
 STR X9,[X2] |                         ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-CASP-rs1.t
$KIT_WRAP ./MP+src-CASP-rs1.exe -q $LITMUSOPTS || echo "KIT: MP+src-CASP-rs1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-CASP-rs2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-CASP-rs2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-CASP-rs2

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; int64_t 1:X1=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0; int64_t 1:X11=0;
}
 P0             | P1                      ;
 MOV X9,#1      | CASP X0,X1,X10,X11,[X2] ;
 STR X9,[X1]    | EOR X7,X1,X1            ;
 DMB ST         | LDR X5,[X6,X7]          ;
 STR X9,[X2,#8] |                         ;

exists (1:X1=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-CASP-rs2.t
$KIT_WRAP ./MP+src-CASP-rs2.exe -q $LITMUSOPTS || echo "KIT: MP+src-CASP-rs2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-CASW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-CASW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-CASW

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0          | P1              ;
 MOV X9,#1   | CAS W0,W10,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | LDR X5,[X6,X7]  ;
 STR W9,[X2] |                 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-CASW.t
$KIT_WRAP ./MP+src-CASW.exe -q $LITMUSOPTS || echo "KIT: MP+src-CASW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-CASX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-CASX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-CASX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0          | P1              ;
 MOV X9,#1   | CAS X0,X10,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | LDR X5,[X6,X7]  ;
 STR X9,[X2] |                 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-CASX.t
$KIT_WRAP ./MP+src-CASX.exe -q $LITMUSOPTS || echo "KIT: MP+src-CASX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDADDHW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDADDHW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDADDHW

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0           | P1                 ;
 MOV X9,#1    | LDADDH W10,W0,[X2] ;
 STR X9,[X1]  | EOR X7,X0,X0       ;
 DMB ST       | LDR X5,[X6,X7]     ;
 STRH W9,[X2] |                    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDADDHW.t
$KIT_WRAP ./MP+src-LDADDHW.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDADDHW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDADDX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDADDX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDADDX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDADD X10,X0,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | LDR X5,[X6,X7]    ;
 STR X9,[X2] |                   ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDADDX.t
$KIT_WRAP ./MP+src-LDADDX.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDADDX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDCLRX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDCLRX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDCLRX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDCLR X10,X0,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | LDR X5,[X6,X7]    ;
 STR X9,[X2] |                   ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDCLRX.t
$KIT_WRAP ./MP+src-LDCLRX.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDCLRX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDEORX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDEORX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDEORX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDEOR X10,X0,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | LDR X5,[X6,X7]    ;
 STR X9,[X2] |                   ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDEORX.t
$KIT_WRAP ./MP+src-LDEORX.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDEORX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDPSWX-dst1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDPSWX-dst1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDPSWX-dst1

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDPSW X0,X4,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0     ;
 DMB ST      | LDR X5,[X6,X7]   ;
 STR W9,[X2] |                  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDPSWX-dst1.t
$KIT_WRAP ./MP+src-LDPSWX-dst1.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDPSWX-dst1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDPSWX-dst2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDPSWX-dst2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDPSWX-dst2

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0             | P1               ;
 MOV X9,#1      | LDPSW X4,X0,[X2] ;
 STR X9,[X1]    | EOR X7,X0,X0     ;
 DMB ST         | LDR X5,[X6,X7]   ;
 STR W9,[X2,#4] |                  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDPSWX-dst2.t
$KIT_WRAP ./MP+src-LDPSWX-dst2.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDPSWX-dst2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDPW-dst1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDPW-dst1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDPW-dst1

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDP W0,W4,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | LDR X5,[X6,X7] ;
 STR W9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDPW-dst1.t
$KIT_WRAP ./MP+src-LDPW-dst1.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDPW-dst1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDPW-dst2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDPW-dst2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDPW-dst2

{
 int64_t x=0;
 int32_t y[2]={0,0};
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int32_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0             | P1             ;
 MOV X9,#1      | LDP W4,W0,[X2] ;
 STR X9,[X1]    | EOR X7,X0,X0   ;
 DMB ST         | LDR X5,[X6,X7] ;
 STR W9,[X2,#4] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDPW-dst2.t
$KIT_WRAP ./MP+src-LDPW-dst2.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDPW-dst2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDPX-dst1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDPX-dst1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDPX-dst1

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDP X0,X4,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | LDR X5,[X6,X7] ;
 STR X9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDPX-dst1.t
$KIT_WRAP ./MP+src-LDPX-dst1.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDPX-dst1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDPX-dst2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDPX-dst2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDPX-dst2

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0             | P1             ;
 MOV X9,#1      | LDP X4,X0,[X2] ;
 STR X9,[X1]    | EOR X7,X0,X0   ;
 DMB ST         | LDR X5,[X6,X7] ;
 STR X9,[X2,#8] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDPX-dst2.t
$KIT_WRAP ./MP+src-LDPX-dst2.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDPX-dst2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDRBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDRBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDRBW

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1             ;
 MOV X9,#1    | LDRB W0,[X2]   ;
 STR X9,[X1]  | EOR X7,X0,X0   ;
 DMB ST       | LDR X5,[X6,X7] ;
 STRB W9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDRBW.t
$KIT_WRAP ./MP+src-LDRBW.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDRBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDRHW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDRHW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDRHW

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1             ;
 MOV X9,#1    | LDRH W0,[X2]   ;
 STR X9,[X1]  | EOR X7,X0,X0   ;
 DMB ST       | LDR X5,[X6,X7] ;
 STRH W9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDRHW.t
$KIT_WRAP ./MP+src-LDRHW.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDRHW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDRSBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDRSBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDRSBW

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1             ;
 MOV X9,#1    | LDRSB W0,[X2]  ;
 STR X9,[X1]  | EOR X7,X0,X0   ;
 DMB ST       | LDR X5,[X6,X7] ;
 STRB W9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDRSBW.t
$KIT_WRAP ./MP+src-LDRSBW.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDRSBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDRSBX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDRSBX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDRSBX

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1             ;
 MOV X9,#1    | LDRSB X0,[X2]  ;
 STR X9,[X1]  | EOR X7,X0,X0   ;
 DMB ST       | LDR X5,[X6,X7] ;
 STRB W9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDRSBX.t
$KIT_WRAP ./MP+src-LDRSBX.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDRSBX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDRSHX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDRSHX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDRSHX

{
 int64_t x=0;
 int16_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1             ;
 MOV X9,#1    | LDRSH X0,[X2]  ;
 STR X9,[X1]  | EOR X7,X0,X0   ;
 DMB ST       | LDR X5,[X6,X7] ;
 STRH W9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDRSHX.t
$KIT_WRAP ./MP+src-LDRSHX.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDRSHX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDRSWX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDRSWX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDRSWX

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDRSW X0,[X2]  ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | LDR X5,[X6,X7] ;
 STR W9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDRSWX.t
$KIT_WRAP ./MP+src-LDRSWX.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDRSWX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDRW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDRW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDRW

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR W0,[X2]    ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | LDR X5,[X6,X7] ;
 STR W9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDRW.t
$KIT_WRAP ./MP+src-LDRW.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDRW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDRX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDRX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDRX-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2],#0 ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | LDR X5,[X6,X7] ;
 STR X9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDRX-post.t
$KIT_WRAP ./MP+src-LDRX-post.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDRX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDRX-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDRX-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDRX-pre

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2,#0]! ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | LDR X5,[X6,X7]  ;
 STR X9,[X2] |                 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDRX-pre.t
$KIT_WRAP ./MP+src-LDRX-pre.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDRX-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDRX-reg.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDRX-reg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDRX-reg

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2,X10] ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | LDR X5,[X6,X7]  ;
 STR X9,[X2] |                 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDRX-reg.t
$KIT_WRAP ./MP+src-LDRX-reg.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDRX-reg.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDSETX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDSETX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDSETX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDSET X10,X0,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | LDR X5,[X6,X7]    ;
 STR X9,[X2] |                   ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDSETX.t
$KIT_WRAP ./MP+src-LDSETX.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDSETX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDSMAXX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDSMAXX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDSMAXX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDSMAX X10,X0,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | LDR X5,[X6,X7]     ;
 STR X9,[X2] |                    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDSMAXX.t
$KIT_WRAP ./MP+src-LDSMAXX.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDSMAXX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDUMINX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDUMINX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDUMINX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDUMIN X10,X0,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | LDR X5,[X6,X7]     ;
 STR X9,[X2] |                    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDUMINX.t
$KIT_WRAP ./MP+src-LDUMINX.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDUMINX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDURX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDURX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDURX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDUR X0, [X2]  ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | LDR X5,[X6,X7] ;
 STR X9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDURX.t
$KIT_WRAP ./MP+src-LDURX.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDURX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDXPX-dst1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDXPX-dst1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDXPX-dst1

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDXP X0,X4,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | LDR X5,[X6,X7]  ;
 STR X9,[X2] |                 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDXPX-dst1.t
$KIT_WRAP ./MP+src-LDXPX-dst1.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDXPX-dst1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDXPX-dst2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDXPX-dst2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDXPX-dst2

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0             | P1              ;
 MOV X9,#1      | LDXP X4,X0,[X2] ;
 STR X9,[X1]    | EOR X7,X0,X0    ;
 DMB ST         | LDR X5,[X6,X7]  ;
 STR X9,[X2,#8] |                 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDXPX-dst2.t
$KIT_WRAP ./MP+src-LDXPX-dst2.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDXPX-dst2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDXRBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDXRBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDXRBW

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1             ;
 MOV X9,#1    | LDXRB W0,[X2]  ;
 STR X9,[X1]  | EOR X7,X0,X0   ;
 DMB ST       | LDR X5,[X6,X7] ;
 STRB W9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDXRBW.t
$KIT_WRAP ./MP+src-LDXRBW.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDXRBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDXRW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDXRW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDXRW

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDXR W0,[X2]   ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | LDR X5,[X6,X7] ;
 STR W9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDXRW.t
$KIT_WRAP ./MP+src-LDXRW.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDXRW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-LDXRX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-LDXRX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-LDXRX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDXR X0,[X2]   ;
 STR X9,[X1] | EOR X7,X0,X0   ;
 DMB ST      | LDR X5,[X6,X7] ;
 STR X9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-LDXRX.t
$KIT_WRAP ./MP+src-LDXRX.exe -q $LITMUSOPTS || echo "KIT: MP+src-LDXRX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-SWPBW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-SWPBW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-SWPBW

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0           | P1               ;
 MOV X9,#1    | SWPB W10,W0,[X2] ;
 STR X9,[X1]  | EOR X7,X0,X0     ;
 DMB ST       | LDR X5,[X6,X7]   ;
 STRB W9,[X2] |                  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-SWPBW.t
$KIT_WRAP ./MP+src-SWPBW.exe -q $LITMUSOPTS || echo "KIT: MP+src-SWPBW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+src-SWPX.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+src-SWPX.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+src-SWPX

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X10=0;
}
 P0          | P1              ;
 MOV X9,#1   | SWP X10,X0,[X2] ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | LDR X5,[X6,X7]  ;
 STR X9,[X2] |                 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+src-SWPX.t
$KIT_WRAP ./MP+src-SWPX.exe -q $LITMUSOPTS || echo "KIT: MP+src-SWPX.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-addr-LDP-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-addr-LDP-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-addr-LDP-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | ADD X8,X3,X7       ;
 STR X9,[X2] | LDP X4,X11,[X8],#0 ;
             | SUB X10,X8,X8      ;
             | LDR X5,[X6,X10]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-addr-LDP-post.t
$KIT_WRAP ./MP+wb-addr-LDP-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-addr-LDP-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-addr-LDP-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-addr-LDP-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-addr-LDP-pre

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0; int64_t 1:X11=0;
}
 P0          | P1                  ;
 MOV X9,#1   | LDR X0,[X2]         ;
 STR X9,[X1] | EOR X7,X0,X0        ;
 DMB ST      | ADD X8,X3,X7        ;
 STR X9,[X2] | LDP X4,X11,[X8,#0]! ;
             | SUB X10,X8,X8       ;
             | LDR X5,[X6,X10]     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-addr-LDP-pre.t
$KIT_WRAP ./MP+wb-addr-LDP-pre.exe -q $LITMUSOPTS || echo "KIT: MP+wb-addr-LDP-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-addr-LDR-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-addr-LDR-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-addr-LDR-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | ADD X8,X3,X7    ;
 STR X9,[X2] | LDR X4,[X8],#0  ;
             | SUB X10,X8,X8   ;
             | LDR X5,[X6,X10] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-addr-LDR-post.t
$KIT_WRAP ./MP+wb-addr-LDR-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-addr-LDR-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-addr-LDR-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-addr-LDR-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-addr-LDR-pre

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X10=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | ADD X8,X3,X7    ;
 STR X9,[X2] | LDR X4,[X8,#0]! ;
             | SUB X10,X8,X8   ;
             | LDR X5,[X6,X10] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-addr-LDR-pre.t
$KIT_WRAP ./MP+wb-addr-LDR-pre.exe -q $LITMUSOPTS || echo "KIT: MP+wb-addr-LDR-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-addr-STP-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-addr-STP-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-addr-STP-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0; int64_t 1:X10=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | EOR X7,X0,X0      ;
 DMB ST      | ADD X8,X3,X7      ;
 STR X9,[X2] | STP X9,X9,[X8],#0 ;
             | SUB X10,X8,X8     ;
             | LDR X5,[X6,X10]   ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-addr-STP-post.t
$KIT_WRAP ./MP+wb-addr-STP-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-addr-STP-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-addr-STP-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-addr-STP-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-addr-STP-pre

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0; int64_t 1:X10=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | EOR X7,X0,X0       ;
 DMB ST      | ADD X8,X3,X7       ;
 STR X9,[X2] | STP X9,X9,[X8,#0]! ;
             | SUB X10,X8,X8      ;
             | LDR X5,[X6,X10]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-addr-STP-pre.t
$KIT_WRAP ./MP+wb-addr-STP-pre.exe -q $LITMUSOPTS || echo "KIT: MP+wb-addr-STP-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-addr-STR-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-addr-STR-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-addr-STR-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0; int64_t 1:X10=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | ADD X8,X3,X7    ;
 STR X9,[X2] | STR X9,[X8],#0  ;
             | SUB X10,X8,X8   ;
             | LDR X5,[X6,X10] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-addr-STR-post.t
$KIT_WRAP ./MP+wb-addr-STR-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-addr-STR-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-addr-STR-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-addr-STR-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-addr-STR-pre

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0; int64_t 1:X8=0; int64_t 1:X9=0; int64_t 1:X10=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | EOR X7,X0,X0    ;
 DMB ST      | ADD X8,X3,X7    ;
 STR X9,[X2] | STR X9,[X8,#0]! ;
             | SUB X10,X8,X8   ;
             | LDR X5,[X6,X10] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-addr-STR-pre.t
$KIT_WRAP ./MP+wb-addr-STR-pre.exe -q $LITMUSOPTS || echo "KIT: MP+wb-addr-STR-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-data-STPW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-data-STPW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-data-STPW-post

{
 int64_t x=0;
 int64_t y=0;
 int32_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | STP W0,W0,[X3],#0 ;
 DMB ST      | SUB X7,X3,X3      ;
 STR X9,[X2] | LDR X5,[X6,X7]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-data-STPW-post.t
$KIT_WRAP ./MP+wb-data-STPW-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-data-STPW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-data-STPW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-data-STPW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-data-STPW-pre

{
 int64_t x=0;
 int64_t y=0;
 int32_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | STP W0,W0,[X3,#0]! ;
 DMB ST      | SUB X7,X3,X3       ;
 STR X9,[X2] | LDR X5,[X6,X7]     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-data-STPW-pre.t
$KIT_WRAP ./MP+wb-data-STPW-pre.exe -q $LITMUSOPTS || echo "KIT: MP+wb-data-STPW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-data-STPX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-data-STPX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-data-STPX-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDR X0,[X2]       ;
 STR X9,[X1] | STP X0,X0,[X3],#0 ;
 DMB ST      | SUB X7,X3,X3      ;
 STR X9,[X2] | LDR X5,[X6,X7]    ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-data-STPX-post.t
$KIT_WRAP ./MP+wb-data-STPX-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-data-STPX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-data-STPX-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-data-STPX-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-data-STPX-pre

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1                 ;
 MOV X9,#1   | LDR X0,[X2]        ;
 STR X9,[X1] | STP X0,X0,[X3,#0]! ;
 DMB ST      | SUB X7,X3,X3       ;
 STR X9,[X2] | LDR X5,[X6,X7]     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-data-STPX-pre.t
$KIT_WRAP ./MP+wb-data-STPX-pre.exe -q $LITMUSOPTS || echo "KIT: MP+wb-data-STPX-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-data-STRBW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-data-STRBW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-data-STRBW-post

{
 int64_t x=0;
 int64_t y=0;
 int8_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | STRB W0,[X3],#0 ;
 DMB ST      | SUB X7,X3,X3    ;
 STR X9,[X2] | LDR X5,[X6,X7]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-data-STRBW-post.t
$KIT_WRAP ./MP+wb-data-STRBW-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-data-STRBW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-data-STRBW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-data-STRBW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-data-STRBW-pre

{
 int64_t x=0;
 int64_t y=0;
 int8_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDR X0,[X2]      ;
 STR X9,[X1] | STRB W0,[X3,#0]! ;
 DMB ST      | SUB X7,X3,X3     ;
 STR X9,[X2] | LDR X5,[X6,X7]   ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-data-STRBW-pre.t
$KIT_WRAP ./MP+wb-data-STRBW-pre.exe -q $LITMUSOPTS || echo "KIT: MP+wb-data-STRBW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-data-STRHW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-data-STRHW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-data-STRHW-post

{
 int64_t x=0;
 int64_t y=0;
 int16_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | STRH W0,[X3],#0 ;
 DMB ST      | SUB X7,X3,X3    ;
 STR X9,[X2] | LDR X5,[X6,X7]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-data-STRHW-post.t
$KIT_WRAP ./MP+wb-data-STRHW-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-data-STRHW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-data-STRHW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-data-STRHW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-data-STRHW-pre

{
 int64_t x=0;
 int64_t y=0;
 int16_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDR X0,[X2]      ;
 STR X9,[X1] | STRH W0,[X3,#0]! ;
 DMB ST      | SUB X7,X3,X3     ;
 STR X9,[X2] | LDR X5,[X6,X7]   ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-data-STRHW-pre.t
$KIT_WRAP ./MP+wb-data-STRHW-pre.exe -q $LITMUSOPTS || echo "KIT: MP+wb-data-STRHW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-data-STRW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-data-STRW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-data-STRW-post

{
 int64_t x=0;
 int64_t y=0;
 int32_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | STR W0,[X3],#0 ;
 DMB ST      | SUB X7,X3,X3   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-data-STRW-post.t
$KIT_WRAP ./MP+wb-data-STRW-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-data-STRW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-data-STRW-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-data-STRW-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-data-STRW-pre

{
 int64_t x=0;
 int64_t y=0;
 int32_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | STR W0,[X3,#0]! ;
 DMB ST      | SUB X7,X3,X3    ;
 STR X9,[X2] | LDR X5,[X6,X7]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-data-STRW-pre.t
$KIT_WRAP ./MP+wb-data-STRW-pre.exe -q $LITMUSOPTS || echo "KIT: MP+wb-data-STRW-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-data-STRX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-data-STRX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-data-STRX-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | STR X0,[X3],#0 ;
 DMB ST      | SUB X7,X3,X3   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-data-STRX-post.t
$KIT_WRAP ./MP+wb-data-STRX-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-data-STRX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-data-STRX-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-data-STRX-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-data-STRX-pre

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | STR X0,[X3,#0]! ;
 DMB ST      | SUB X7,X3,X3    ;
 STR X9,[X2] | LDR X5,[X6,X7]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-data-STRX-pre.t
$KIT_WRAP ./MP+wb-data-STRX-pre.exe -q $LITMUSOPTS || echo "KIT: MP+wb-data-STRX-pre.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-ldval-LDPX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-ldval-LDPX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-ldval-LDPX-post

{
 int64_t x=0;
 int64_t y[2]={0,0};
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X4=0; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1                ;
 MOV X9,#1   | LDP X0,X4,[X2],#0 ;
 STR X9,[X1] | SUB X7,X2,X2      ;
 DMB ST      | LDR X5,[X6,X7]    ;
 STR X9,[X2] |                   ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-ldval-LDPX-post.t
$KIT_WRAP ./MP+wb-ldval-LDPX-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-ldval-LDPX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-ldval-LDRBW-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-ldval-LDRBW-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-ldval-LDRBW-post

{
 int64_t x=0;
 int8_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int32_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0           | P1              ;
 MOV X9,#1    | LDRB W0,[X2],#0 ;
 STR X9,[X1]  | SUB X7,X2,X2    ;
 DMB ST       | LDR X5,[X6,X7]  ;
 STRB W9,[X2] |                 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-ldval-LDRBW-post.t
$KIT_WRAP ./MP+wb-ldval-LDRBW-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-ldval-LDRBW-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-ldval-LDRSWX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-ldval-LDRSWX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-ldval-LDRSWX-post

{
 int64_t x=0;
 int32_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1               ;
 MOV X9,#1   | LDRSW X0,[X2],#0 ;
 STR X9,[X1] | SUB X7,X2,X2     ;
 DMB ST      | LDR X5,[X6,X7]   ;
 STR W9,[X2] |                  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-ldval-LDRSWX-post.t
$KIT_WRAP ./MP+wb-ldval-LDRSWX-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-ldval-LDRSWX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-ldval-LDRX-post.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-ldval-LDRX-post.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-ldval-LDRX-post

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2],#0 ;
 STR X9,[X1] | SUB X7,X2,X2   ;
 DMB ST      | LDR X5,[X6,X7] ;
 STR X9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-ldval-LDRX-post.t
$KIT_WRAP ./MP+wb-ldval-LDRX-post.exe -q $LITMUSOPTS || echo "KIT: MP+wb-ldval-LDRX-post.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+wb-ldval-LDRX-pre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for deps-a64/MP+wb-ldval-LDRX-pre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+wb-ldval-LDRX-pre

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y; int64_t 0:X9=0;
 int64_t 1:X0=0; 1:X2=y; 1:X3=z; int64_t 1:X5=0; 1:X6=x; int64_t 1:X7=0;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2,#0]! ;
 STR X9,[X1] | SUB X7,X2,X2    ;
 DMB ST      | LDR X5,[X6,X7]  ;
 STR X9,[X2] |                 ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+wb-ldval-LDRX-pre.t
$KIT_WRAP ./MP+wb-ldval-LDRX-pre.exe -q $LITMUSOPTS || echo "KIT: MP+wb-ldval-LDRX-pre.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../gen/cfg/arm64.cfg -o ../../litmus-extra/arm64-deps/src/deps-a64 deps-a64/LB+addr-CAS.litmus deps-a64/LB+addr-CASP.litmus deps-a64/LB+addr-LDADD.litmus deps-a64/LB+addr-LDSET.litmus deps-a64/LB+addr-STPW-base.litmus deps-a64/LB+addr-STPW-post.litmus deps-a64/LB+addr-STPW-pre.litmus deps-a64/LB+addr-STPX-base.litmus deps-a64/LB+addr-STPX-post.litmus deps-a64/LB+addr-STPX-pre.litmus deps-a64/LB+addr-STRBW-base.litmus deps-a64/LB+addr-STRBW-lsl.litmus deps-a64/LB+addr-STRBW-post.litmus deps-a64/LB+addr-STRBW-pre.litmus deps-a64/LB+addr-STRBW-reg.litmus deps-a64/LB+addr-STRBW-sxtw.litmus deps-a64/LB+addr-STRBW-uxtw.litmus deps-a64/LB+addr-STRHW-base.litmus deps-a64/LB+addr-STRHW-lsl.litmus deps-a64/LB+addr-STRHW-post.litmus deps-a64/LB+addr-STRHW-pre.litmus deps-a64/LB+addr-STRHW-reg.litmus deps-a64/LB+addr-STRHW-sxtw.litmus deps-a64/LB+addr-STRHW-uxtw.litmus deps-a64/LB+addr-STRW-base.litmus deps-a64/LB+addr-STRW-lsl.litmus deps-a64/LB+addr-STRW-post.litmus deps-a64/LB+addr-STRW-pre.litmus deps-a64/LB+addr-STRW-reg.litmus deps-a64/LB+addr-STRW-sxtw.litmus deps-a64/LB+addr-STRW-uxtw.litmus deps-a64/LB+addr-STRX-base.litmus deps-a64/LB+addr-STRX-lsl.litmus deps-a64/LB+addr-STRX-post.litmus deps-a64/LB+addr-STRX-pre.litmus deps-a64/LB+addr-STRX-reg.litmus deps-a64/LB+addr-STRX-sxtw.litmus deps-a64/LB+addr-STRX-uxtw.litmus deps-a64/LB+addr-STURBW.litmus deps-a64/LB+addr-STURHW.litmus deps-a64/LB+addr-STURW.litmus deps-a64/LB+addr-STURX.litmus deps-a64/LB+addr-STXR.litmus deps-a64/LB+addr-SWP.litmus deps-a64/LB+cas-cmp-CASAX.litmus deps-a64/LB+cas-cmp-CASBW.litmus deps-a64/LB+cas-cmp-CASHW.litmus deps-a64/LB+cas-cmp-CASP1.litmus deps-a64/LB+cas-cmp-CASP2.litmus deps-a64/LB+cas-cmp-CASW.litmus deps-a64/LB+cas-cmp-CASX.litmus deps-a64/LB+ctrl-ADDS-BEQ.litmus deps-a64/LB+ctrl-ANDS-BEQ.litmus deps-a64/LB+ctrl-CBNZ-W.litmus deps-a64/LB+ctrl-CBNZ-X.litmus deps-a64/LB+ctrl-CBZ-W.litmus deps-a64/LB+ctrl-CBZ-X.litmus deps-a64/LB+ctrl-CCMN-src.litmus deps-a64/LB+ctrl-CCMP-cond.litmus deps-a64/LB+ctrl-CCMP-src.litmus deps-a64/LB+ctrl-CCMPreg-src.litmus deps-a64/LB+ctrl-CMN-BEQ.litmus deps-a64/LB+ctrl-CMP-BEQ.litmus deps-a64/LB+ctrl-CMP-BNE.litmus deps-a64/LB+ctrl-CMPW-BGE.litmus deps-a64/LB+ctrl-CMPreg-BNE.litmus deps-a64/LB+ctrl-EOR-CBNZ.litmus deps-a64/LB+ctrl-SUBS-BEQ.litmus deps-a64/LB+ctrl-TBNZ-X.litmus deps-a64/LB+ctrl-TBZ-W.litmus deps-a64/LB+ctrl-TBZ-X.litmus deps-a64/LB+ctrl-TST-BNE.litmus deps-a64/LB+ctrl-none-B.litmus deps-a64/LB+ctrl-none-flags-kill.litmus deps-a64/LB+data-CASBW.litmus deps-a64/LB+data-CASHW.litmus deps-a64/LB+data-CASP-read1.litmus deps-a64/LB+data-CASP-read2.litmus deps-a64/LB+data-CASW.litmus deps-a64/LB+data-CASX.litmus deps-a64/LB+data-LDADDBW.litmus deps-a64/LB+data-LDADDX.litmus deps-a64/LB+data-LDEORX.litmus deps-a64/LB+data-LDSETX.litmus deps-a64/LB+data-LDSMAXX.litmus deps-a64/LB+data-LDUMAXX.litmus deps-a64/LB+data-STPW-base-dep1-read1.litmus deps-a64/LB+data-STPW-base-dep1-read2.litmus deps-a64/LB+data-STPW-base-dep2-read1.litmus deps-a64/LB+data-STPW-base-dep2-read2.litmus deps-a64/LB+data-STPW-post-dep1-read1.litmus deps-a64/LB+data-STPW-post-dep1-read2.litmus deps-a64/LB+data-STPW-post-dep2-read1.litmus deps-a64/LB+data-STPW-post-dep2-read2.litmus deps-a64/LB+data-STPW-pre-dep1-read1.litmus deps-a64/LB+data-STPW-pre-dep1-read2.litmus deps-a64/LB+data-STPW-pre-dep2-read1.litmus deps-a64/LB+data-STPW-pre-dep2-read2.litmus deps-a64/LB+data-STPX-base-dep1-read1.litmus deps-a64/LB+data-STPX-base-dep1-read2.litmus deps-a64/LB+data-STPX-base-dep2-read1.litmus deps-a64/LB+data-STPX-base-dep2-read2.litmus deps-a64/LB+data-STPX-post-dep1-read1.litmus deps-a64/LB+data-STPX-post-dep1-read2.litmus deps-a64/LB+data-STPX-post-dep2-read1.litmus deps-a64/LB+data-STPX-post-dep2-read2.litmus deps-a64/LB+data-STPX-pre-dep1-read1.litmus deps-a64/LB+data-STPX-pre-dep1-read2.litmus deps-a64/LB+data-STPX-pre-dep2-read1.litmus deps-a64/LB+data-STPX-pre-dep2-read2.litmus deps-a64/LB+data-STRBW-base.litmus deps-a64/LB+data-STRBW-lsl.litmus deps-a64/LB+data-STRBW-post.litmus deps-a64/LB+data-STRBW-pre.litmus deps-a64/LB+data-STRBW-reg.litmus deps-a64/LB+data-STRBW-sxtw.litmus deps-a64/LB+data-STRBW-uxtw.litmus deps-a64/LB+data-STRHW-base.litmus deps-a64/LB+data-STRHW-lsl.litmus deps-a64/LB+data-STRHW-post.litmus deps-a64/LB+data-STRHW-pre.litmus deps-a64/LB+data-STRHW-reg.litmus deps-a64/LB+data-STRHW-sxtw.litmus deps-a64/LB+data-STRHW-uxtw.litmus deps-a64/LB+data-STRW-base.litmus deps-a64/LB+data-STRW-lsl.litmus deps-a64/LB+data-STRW-post.litmus deps-a64/LB+data-STRW-pre.litmus deps-a64/LB+data-STRW-reg.litmus deps-a64/LB+data-STRW-sxtw.litmus deps-a64/LB+data-STRW-uxtw.litmus deps-a64/LB+data-STRX-base.litmus deps-a64/LB+data-STRX-lsl.litmus deps-a64/LB+data-STRX-post.litmus deps-a64/LB+data-STRX-pre.litmus deps-a64/LB+data-STRX-reg.litmus deps-a64/LB+data-STRX-sxtw.litmus deps-a64/LB+data-STRX-uxtw.litmus deps-a64/LB+data-STURBW.litmus deps-a64/LB+data-STURHW.litmus deps-a64/LB+data-STURW.litmus deps-a64/LB+data-STURX.litmus deps-a64/LB+data-STXP.litmus deps-a64/LB+data-STXRBW.litmus deps-a64/LB+data-STXRHW.litmus deps-a64/LB+data-STXRW.litmus deps-a64/LB+data-STXRX.litmus deps-a64/LB+data-SWPBW.litmus deps-a64/LB+data-SWPHW.litmus deps-a64/LB+data-SWPW.litmus deps-a64/LB+data-SWPX.litmus deps-a64/LB+pick-CSEL-src1-sel-data.litmus deps-a64/LB+pick-CSEL-src2-unsel-data.litmus deps-a64/LB+pick-cond-CSEL-addr.litmus deps-a64/LB+pick-cond-CSEL-data.litmus deps-a64/LB+pick-cond-CSET-addr.litmus deps-a64/LB+pick-cond-CSINC-data.litmus deps-a64/LB+pick-cond-CSINV-data.litmus deps-a64/LB+pick-cond-CSNEG-data.litmus deps-a64/LB+wb-data-STPX-post.litmus deps-a64/LB+wb-data-STRBW-post.litmus deps-a64/LB+wb-data-STRBW-pre.litmus deps-a64/LB+wb-data-STRX-post.litmus deps-a64/LB+wb-data-STRX-pre.litmus deps-a64/MP+addr-CASAX.litmus deps-a64/MP+addr-CASBW.litmus deps-a64/MP+addr-CASHW.litmus deps-a64/MP+addr-CASPW.litmus deps-a64/MP+addr-CASPX.litmus deps-a64/MP+addr-CASW.litmus deps-a64/MP+addr-CASX.litmus deps-a64/MP+addr-LDADDAX.litmus deps-a64/MP+addr-LDADDBW.litmus deps-a64/MP+addr-LDADDHW.litmus deps-a64/MP+addr-LDADDW.litmus deps-a64/MP+addr-LDADDX.litmus deps-a64/MP+addr-LDAPRBW.litmus deps-a64/MP+addr-LDAPRHW.litmus deps-a64/MP+addr-LDAPRW.litmus deps-a64/MP+addr-LDAPRX.litmus deps-a64/MP+addr-LDARBW.litmus deps-a64/MP+addr-LDARHW.litmus deps-a64/MP+addr-LDARW.litmus deps-a64/MP+addr-LDARX.litmus deps-a64/MP+addr-LDAXP.litmus deps-a64/MP+addr-LDAXRX.litmus deps-a64/MP+addr-LDCLRX.litmus deps-a64/MP+addr-LDEORX.litmus deps-a64/MP+addr-LDPSWX-base.litmus deps-a64/MP+addr-LDPSWX-post.litmus deps-a64/MP+addr-LDPSWX-pre.litmus deps-a64/MP+addr-LDPW-base.litmus deps-a64/MP+addr-LDPW-post.litmus deps-a64/MP+addr-LDPW-pre.litmus deps-a64/MP+addr-LDPX-base.litmus deps-a64/MP+addr-LDPX-post.litmus deps-a64/MP+addr-LDPX-pre.litmus deps-a64/MP+addr-LDRBW-base.litmus deps-a64/MP+addr-LDRBW-lsl.litmus deps-a64/MP+addr-LDRBW-post.litmus deps-a64/MP+addr-LDRBW-pre.litmus deps-a64/MP+addr-LDRBW-reg.litmus deps-a64/MP+addr-LDRBW-sxtw.litmus deps-a64/MP+addr-LDRBW-uxtw.litmus deps-a64/MP+addr-LDRHW-base.litmus deps-a64/MP+addr-LDRHW-lsl.litmus deps-a64/MP+addr-LDRHW-post.litmus deps-a64/MP+addr-LDRHW-pre.litmus deps-a64/MP+addr-LDRHW-reg.litmus deps-a64/MP+addr-LDRHW-sxtw.litmus deps-a64/MP+addr-LDRHW-uxtw.litmus deps-a64/MP+addr-LDRSBW-base.litmus deps-a64/MP+addr-LDRSBW-post.litmus deps-a64/MP+addr-LDRSBW-reg.litmus deps-a64/MP+addr-LDRSBX-base.litmus deps-a64/MP+addr-LDRSBX-post.litmus deps-a64/MP+addr-LDRSBX-reg.litmus deps-a64/MP+addr-LDRSHW-base.litmus deps-a64/MP+addr-LDRSHW-post.litmus deps-a64/MP+addr-LDRSHW-reg.litmus deps-a64/MP+addr-LDRSHX-base.litmus deps-a64/MP+addr-LDRSHX-post.litmus deps-a64/MP+addr-LDRSHX-reg.litmus deps-a64/MP+addr-LDRSWX-base.litmus deps-a64/MP+addr-LDRSWX-post.litmus deps-a64/MP+addr-LDRSWX-reg.litmus deps-a64/MP+addr-LDRW-base.litmus deps-a64/MP+addr-LDRW-lsl.litmus deps-a64/MP+addr-LDRW-post.litmus deps-a64/MP+addr-LDRW-pre.litmus deps-a64/MP+addr-LDRW-reg.litmus deps-a64/MP+addr-LDRW-sxtw.litmus deps-a64/MP+addr-LDRW-uxtw.litmus deps-a64/MP+addr-LDRX-base.litmus deps-a64/MP+addr-LDRX-lsl.litmus deps-a64/MP+addr-LDRX-post.litmus deps-a64/MP+addr-LDRX-pre.litmus deps-a64/MP+addr-LDRX-reg.litmus deps-a64/MP+addr-LDRX-sxtw.litmus deps-a64/MP+addr-LDRX-uxtw.litmus deps-a64/MP+addr-LDSETX.litmus deps-a64/MP+addr-LDSMAXX.litmus deps-a64/MP+addr-LDSMINX.litmus deps-a64/MP+addr-LDUMAXX.litmus deps-a64/MP+addr-LDUMINX.litmus deps-a64/MP+addr-LDURBW.litmus deps-a64/MP+addr-LDURHW.litmus deps-a64/MP+addr-LDURSBX.litmus deps-a64/MP+addr-LDURSHX.litmus deps-a64/MP+addr-LDURSWX.litmus deps-a64/MP+addr-LDURW.litmus deps-a64/MP+addr-LDURX.litmus deps-a64/MP+addr-LDXP.litmus deps-a64/MP+addr-LDXRBW.litmus deps-a64/MP+addr-LDXRHW.litmus deps-a64/MP+addr-LDXRW.litmus deps-a64/MP+addr-LDXRX.litmus deps-a64/MP+addr-SWPAX.litmus deps-a64/MP+addr-SWPBW.litmus deps-a64/MP+addr-SWPHW.litmus deps-a64/MP+addr-SWPW.litmus deps-a64/MP+addr-SWPX.litmus deps-a64/MP+alu-ADC.litmus deps-a64/MP+alu-ADCS.litmus deps-a64/MP+alu-ADD-imm.litmus deps-a64/MP+alu-ADD-lsl.litmus deps-a64/MP+alu-ADD-reg1.litmus deps-a64/MP+alu-ADD-reg2.litmus deps-a64/MP+alu-ADD-sxtw.litmus deps-a64/MP+alu-ADD-uxtw.litmus deps-a64/MP+alu-ADDS.litmus deps-a64/MP+alu-AND-imm.litmus deps-a64/MP+alu-AND-reg.litmus deps-a64/MP+alu-ANDS.litmus deps-a64/MP+alu-ASR-imm.litmus deps-a64/MP+alu-ASRV.litmus deps-a64/MP+alu-BFI-dst.litmus deps-a64/MP+alu-BFI-src.litmus deps-a64/MP+alu-BFXIL-src.litmus deps-a64/MP+alu-BIC.litmus deps-a64/MP+alu-BICS.litmus deps-a64/MP+alu-CLS.litmus deps-a64/MP+alu-CLZ.litmus deps-a64/MP+alu-EON.litmus deps-a64/MP+alu-EOR-imm.litmus deps-a64/MP+alu-EOR-reg.litmus deps-a64/MP+alu-EOR-self.litmus deps-a64/MP+alu-EXTR-1.litmus deps-a64/MP+alu-EXTR-2.litmus deps-a64/MP+alu-LSL-imm.litmus deps-a64/MP+alu-LSLV-amount.litmus deps-a64/MP+alu-LSLV.litmus deps-a64/MP+alu-LSR-imm.litmus deps-a64/MP+alu-LSRV.litmus deps-a64/MP+alu-MADD-1.litmus deps-a64/MP+alu-MADD-acc.litmus deps-a64/MP+alu-MNEG.litmus deps-a64/MP+alu-MOV-reg.litmus deps-a64/MP+alu-MOVK-dst.litmus deps-a64/MP+alu-MSUB.litmus deps-a64/MP+alu-MUL.litmus deps-a64/MP+alu-MVN.litmus deps-a64/MP+alu-NEG.litmus deps-a64/MP+alu-ORN.litmus deps-a64/MP+alu-ORR-imm.litmus deps-a64/MP+alu-ORR-reg.litmus deps-a64/MP+alu-RBIT.litmus deps-a64/MP+alu-REV.litmus deps-a64/MP+alu-REV16.litmus deps-a64/MP+alu-REV32.litmus deps-a64/MP+alu-ROR-imm.litmus deps-a64/MP+alu-RORV.litmus deps-a64/MP+alu-SBC.litmus deps-a64/MP+alu-SBCS.litmus deps-a64/MP+alu-SBFX.litmus deps-a64/MP+alu-SDIV-divisor.litmus deps-a64/MP+alu-SDIV.litmus deps-a64/MP+alu-SMADDL.litmus deps-a64/MP+alu-SMSUBL.litmus deps-a64/MP+alu-SMULH.litmus deps-a64/MP+alu-SMULL.litmus deps-a64/MP+alu-SUB-imm.litmus deps-a64/MP+alu-SUB-reg.litmus deps-a64/MP+alu-SUBS.litmus deps-a64/MP+alu-SXTB.litmus deps-a64/MP+alu-SXTH.litmus deps-a64/MP+alu-SXTW.litmus deps-a64/MP+alu-UBFX.litmus deps-a64/MP+alu-UDIV.litmus deps-a64/MP+alu-UMADDL.litmus deps-a64/MP+alu-UMSUBL.litmus deps-a64/MP+alu-UMULH.litmus deps-a64/MP+alu-UMULL.litmus deps-a64/MP+alu-UXTB.litmus deps-a64/MP+alu-UXTH.litmus deps-a64/MP+alu-W-ADD.litmus deps-a64/MP+alu-W-EOR.litmus deps-a64/MP+alu-flags-ADDS-ADC.litmus deps-a64/MP+alu-flags-CCMN-src.litmus deps-a64/MP+alu-flags-CCMP-cond.litmus deps-a64/MP+alu-flags-CCMP-src.litmus deps-a64/MP+alu-flags-CCMPreg-src.litmus deps-a64/MP+alu-flags-CMN-ADC.litmus deps-a64/MP+alu-flags-CMP-ADC.litmus deps-a64/MP+alu-flags-CMP-SBC.litmus deps-a64/MP+alu-flags-CMPreg-ADC.litmus deps-a64/MP+alu-flags-TST-ADC.litmus deps-a64/MP+alu-none-MOVN.litmus deps-a64/MP+alu-none-MOVZ-lsl.litmus deps-a64/MP+alu-none-MOVZ.litmus deps-a64/MP+alu-none-flags-kill.litmus deps-a64/MP+alu-none-kill.litmus deps-a64/MP+cas-rs-fail.litmus deps-a64/MP+cas-rs-ok.litmus deps-a64/MP+ctrl-CBNZ-X.litmus deps-a64/MP+ctrl-CCMP-src.litmus deps-a64/MP+ctrl-CMP-BEQ.litmus deps-a64/MP+ctrl-TBZ-X.litmus deps-a64/MP+ctrlisb-CBNZ-X.litmus deps-a64/MP+ctrlisb-CCMP-src.litmus deps-a64/MP+ctrlisb-CMP-BEQ.litmus deps-a64/MP+ctrlisb-TBZ-X.litmus deps-a64/MP+pick-CINC.litmus deps-a64/MP+pick-CINV.litmus deps-a64/MP+pick-CNEG.litmus deps-a64/MP+pick-CSEL-src1-sel.litmus deps-a64/MP+pick-CSEL-src1-unsel.litmus deps-a64/MP+pick-CSEL-src2-sel.litmus deps-a64/MP+pick-CSEL-src2-unsel.litmus deps-a64/MP+pick-CSINC-src1-sel.litmus deps-a64/MP+pick-CSINC-src1-unsel.litmus deps-a64/MP+pick-CSINC-src2-sel.litmus deps-a64/MP+pick-CSINC-src2-unsel.litmus deps-a64/MP+pick-CSINV-src1-sel.litmus deps-a64/MP+pick-CSINV-src1-unsel.litmus deps-a64/MP+pick-CSINV-src2-sel.litmus deps-a64/MP+pick-CSINV-src2-unsel.litmus deps-a64/MP+pick-CSNEG-src1-sel.litmus deps-a64/MP+pick-CSNEG-src1-unsel.litmus deps-a64/MP+pick-CSNEG-src2-sel.litmus deps-a64/MP+pick-CSNEG-src2-unsel.litmus deps-a64/MP+pick-cond-CSEL.litmus deps-a64/MP+pick-cond-CSET.litmus deps-a64/MP+pick-cond-CSETM.litmus deps-a64/MP+pick-cond-CSINC.litmus deps-a64/MP+pick-cond-CSINV.litmus deps-a64/MP+pick-cond-CSNEG.litmus deps-a64/MP+src-CASBW.litmus deps-a64/MP+src-CASP-rs1.litmus deps-a64/MP+src-CASP-rs2.litmus deps-a64/MP+src-CASW.litmus deps-a64/MP+src-CASX.litmus deps-a64/MP+src-LDADDHW.litmus deps-a64/MP+src-LDADDX.litmus deps-a64/MP+src-LDCLRX.litmus deps-a64/MP+src-LDEORX.litmus deps-a64/MP+src-LDPSWX-dst1.litmus deps-a64/MP+src-LDPSWX-dst2.litmus deps-a64/MP+src-LDPW-dst1.litmus deps-a64/MP+src-LDPW-dst2.litmus deps-a64/MP+src-LDPX-dst1.litmus deps-a64/MP+src-LDPX-dst2.litmus deps-a64/MP+src-LDRBW.litmus deps-a64/MP+src-LDRHW.litmus deps-a64/MP+src-LDRSBW.litmus deps-a64/MP+src-LDRSBX.litmus deps-a64/MP+src-LDRSHX.litmus deps-a64/MP+src-LDRSWX.litmus deps-a64/MP+src-LDRW.litmus deps-a64/MP+src-LDRX-post.litmus deps-a64/MP+src-LDRX-pre.litmus deps-a64/MP+src-LDRX-reg.litmus deps-a64/MP+src-LDSETX.litmus deps-a64/MP+src-LDSMAXX.litmus deps-a64/MP+src-LDUMINX.litmus deps-a64/MP+src-LDURBW.litmus deps-a64/MP+src-LDURSWX.litmus deps-a64/MP+src-LDURX.litmus deps-a64/MP+src-LDXPX-dst1.litmus deps-a64/MP+src-LDXPX-dst2.litmus deps-a64/MP+src-LDXRBW.litmus deps-a64/MP+src-LDXRW.litmus deps-a64/MP+src-LDXRX.litmus deps-a64/MP+src-SWPBW.litmus deps-a64/MP+src-SWPX.litmus deps-a64/MP+wb-addr-LDP-post.litmus deps-a64/MP+wb-addr-LDP-pre.litmus deps-a64/MP+wb-addr-LDR-post.litmus deps-a64/MP+wb-addr-LDR-pre.litmus deps-a64/MP+wb-addr-STP-post.litmus deps-a64/MP+wb-addr-STP-pre.litmus deps-a64/MP+wb-addr-STR-post.litmus deps-a64/MP+wb-addr-STR-pre.litmus deps-a64/MP+wb-data-STPW-post.litmus deps-a64/MP+wb-data-STPW-pre.litmus deps-a64/MP+wb-data-STPX-post.litmus deps-a64/MP+wb-data-STPX-pre.litmus deps-a64/MP+wb-data-STRBW-post.litmus deps-a64/MP+wb-data-STRBW-pre.litmus deps-a64/MP+wb-data-STRHW-post.litmus deps-a64/MP+wb-data-STRHW-pre.litmus deps-a64/MP+wb-data-STRW-post.litmus deps-a64/MP+wb-data-STRW-pre.litmus deps-a64/MP+wb-data-STRX-post.litmus deps-a64/MP+wb-data-STRX-pre.litmus deps-a64/MP+wb-ldval-LDPX-post.litmus deps-a64/MP+wb-ldval-LDRBW-post.litmus deps-a64/MP+wb-ldval-LDRSWX-post.litmus deps-a64/MP+wb-ldval-LDRX-post.litmus deps-a64/MP+wb-ldval-LDRX-pre.litmus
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
/* memory: direct */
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
