#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+dmb.ish+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.ish+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.ish+dmb.sy
"barrier test: 2+2W, P0 dmb.ish, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISH     | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.ish+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.ish+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.ish+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.ishld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.ishld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.ishld+dmb.sy
"barrier test: 2+2W, P0 dmb.ishld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISHLD   | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.ishld+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.ishld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.ishld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.ishlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.ishlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.ishlds
"barrier test: 2+2W, P0 dmb.ishld, P1 dmb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISHLD   | DMB ISHLD   ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.ishlds.t
$KIT_WRAP ./2+2W+dmb.ishlds.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.ishlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.ishs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.ishs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.ishs
"barrier test: 2+2W, P0 dmb.ish, P1 dmb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISH     | DMB ISH     ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.ishs.t
$KIT_WRAP ./2+2W+dmb.ishs.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.ishs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.ishst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.ishst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.ishst+dmb.sy
"barrier test: 2+2W, P0 dmb.ishst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISHST   | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.ishst+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.ishst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.ishst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.ishsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.ishsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.ishsts
"barrier test: 2+2W, P0 dmb.ishst, P1 dmb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISHST   | DMB ISHST   ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.ishsts.t
$KIT_WRAP ./2+2W+dmb.ishsts.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.ishsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.ld+dmb.sy
"barrier test: 2+2W, P0 dmb.ld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB LD      | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.lds
"barrier test: 2+2W, P0 dmb.ld, P1 dmb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB LD      | DMB LD      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.lds.t
$KIT_WRAP ./2+2W+dmb.lds.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.nsh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.nsh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.nsh+dmb.sy
"barrier test: 2+2W, P0 dmb.nsh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSH     | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.nsh+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.nsh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.nsh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.nshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.nshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.nshld+dmb.sy
"barrier test: 2+2W, P0 dmb.nshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSHLD   | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.nshld+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.nshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.nshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.nshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.nshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.nshlds
"barrier test: 2+2W, P0 dmb.nshld, P1 dmb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSHLD   | DMB NSHLD   ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.nshlds.t
$KIT_WRAP ./2+2W+dmb.nshlds.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.nshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.nshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.nshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.nshs
"barrier test: 2+2W, P0 dmb.nsh, P1 dmb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSH     | DMB NSH     ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.nshs.t
$KIT_WRAP ./2+2W+dmb.nshs.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.nshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.nshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.nshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.nshst+dmb.sy
"barrier test: 2+2W, P0 dmb.nshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSHST   | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.nshst+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.nshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.nshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.nshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.nshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.nshsts
"barrier test: 2+2W, P0 dmb.nshst, P1 dmb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSHST   | DMB NSHST   ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.nshsts.t
$KIT_WRAP ./2+2W+dmb.nshsts.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.nshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.osh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.osh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.osh+dmb.sy
"barrier test: 2+2W, P0 dmb.osh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSH     | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.osh+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.osh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.osh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.oshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.oshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.oshld+dmb.sy
"barrier test: 2+2W, P0 dmb.oshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSHLD   | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.oshld+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.oshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.oshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.oshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.oshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.oshlds
"barrier test: 2+2W, P0 dmb.oshld, P1 dmb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSHLD   | DMB OSHLD   ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.oshlds.t
$KIT_WRAP ./2+2W+dmb.oshlds.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.oshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.oshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.oshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.oshs
"barrier test: 2+2W, P0 dmb.osh, P1 dmb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSH     | DMB OSH     ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.oshs.t
$KIT_WRAP ./2+2W+dmb.oshs.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.oshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.oshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.oshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.oshst+dmb.sy
"barrier test: 2+2W, P0 dmb.oshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSHST   | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.oshst+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.oshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.oshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.oshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.oshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.oshsts
"barrier test: 2+2W, P0 dmb.oshst, P1 dmb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSHST   | DMB OSHST   ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.oshsts.t
$KIT_WRAP ./2+2W+dmb.oshsts.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.oshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.st+dmb.sy
"barrier test: 2+2W, P0 dmb.st, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ST      | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.st+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sts
"barrier test: 2+2W, P0 dmb.st, P1 dmb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ST      | DMB ST      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.sts.t
$KIT_WRAP ./2+2W+dmb.sts.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sys
"barrier test: 2+2W, P0 dmb.sy, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dmb.sys.t
$KIT_WRAP ./2+2W+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.ish+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.ish+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.ish+dmb.sy
"barrier test: 2+2W, P0 dsb.ish, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISH     | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.ish+dmb.sy.t
$KIT_WRAP ./2+2W+dsb.ish+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.ish+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.ishld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.ishld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.ishld+dmb.sy
"barrier test: 2+2W, P0 dsb.ishld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISHLD   | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.ishld+dmb.sy.t
$KIT_WRAP ./2+2W+dsb.ishld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.ishld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.ishlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.ishlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.ishlds
"barrier test: 2+2W, P0 dsb.ishld, P1 dsb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISHLD   | DSB ISHLD   ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.ishlds.t
$KIT_WRAP ./2+2W+dsb.ishlds.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.ishlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.ishs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.ishs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.ishs
"barrier test: 2+2W, P0 dsb.ish, P1 dsb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISH     | DSB ISH     ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.ishs.t
$KIT_WRAP ./2+2W+dsb.ishs.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.ishs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.ishst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.ishst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.ishst+dmb.sy
"barrier test: 2+2W, P0 dsb.ishst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISHST   | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.ishst+dmb.sy.t
$KIT_WRAP ./2+2W+dsb.ishst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.ishst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.ishsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.ishsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.ishsts
"barrier test: 2+2W, P0 dsb.ishst, P1 dsb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISHST   | DSB ISHST   ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.ishsts.t
$KIT_WRAP ./2+2W+dsb.ishsts.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.ishsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.ld+dmb.sy
"barrier test: 2+2W, P0 dsb.ld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB LD      | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.ld+dmb.sy.t
$KIT_WRAP ./2+2W+dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.lds
"barrier test: 2+2W, P0 dsb.ld, P1 dsb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB LD      | DSB LD      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.lds.t
$KIT_WRAP ./2+2W+dsb.lds.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.nsh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.nsh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.nsh+dmb.sy
"barrier test: 2+2W, P0 dsb.nsh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSH     | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.nsh+dmb.sy.t
$KIT_WRAP ./2+2W+dsb.nsh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.nsh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.nshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.nshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.nshld+dmb.sy
"barrier test: 2+2W, P0 dsb.nshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSHLD   | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.nshld+dmb.sy.t
$KIT_WRAP ./2+2W+dsb.nshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.nshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.nshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.nshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.nshlds
"barrier test: 2+2W, P0 dsb.nshld, P1 dsb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSHLD   | DSB NSHLD   ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.nshlds.t
$KIT_WRAP ./2+2W+dsb.nshlds.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.nshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.nshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.nshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.nshs
"barrier test: 2+2W, P0 dsb.nsh, P1 dsb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSH     | DSB NSH     ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.nshs.t
$KIT_WRAP ./2+2W+dsb.nshs.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.nshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.nshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.nshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.nshst+dmb.sy
"barrier test: 2+2W, P0 dsb.nshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSHST   | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.nshst+dmb.sy.t
$KIT_WRAP ./2+2W+dsb.nshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.nshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.nshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.nshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.nshsts
"barrier test: 2+2W, P0 dsb.nshst, P1 dsb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSHST   | DSB NSHST   ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.nshsts.t
$KIT_WRAP ./2+2W+dsb.nshsts.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.nshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.osh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.osh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.osh+dmb.sy
"barrier test: 2+2W, P0 dsb.osh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSH     | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.osh+dmb.sy.t
$KIT_WRAP ./2+2W+dsb.osh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.osh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.oshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.oshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.oshld+dmb.sy
"barrier test: 2+2W, P0 dsb.oshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSHLD   | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.oshld+dmb.sy.t
$KIT_WRAP ./2+2W+dsb.oshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.oshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.oshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.oshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.oshlds
"barrier test: 2+2W, P0 dsb.oshld, P1 dsb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSHLD   | DSB OSHLD   ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.oshlds.t
$KIT_WRAP ./2+2W+dsb.oshlds.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.oshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.oshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.oshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.oshs
"barrier test: 2+2W, P0 dsb.osh, P1 dsb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSH     | DSB OSH     ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.oshs.t
$KIT_WRAP ./2+2W+dsb.oshs.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.oshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.oshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.oshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.oshst+dmb.sy
"barrier test: 2+2W, P0 dsb.oshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSHST   | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.oshst+dmb.sy.t
$KIT_WRAP ./2+2W+dsb.oshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.oshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.oshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.oshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.oshsts
"barrier test: 2+2W, P0 dsb.oshst, P1 dsb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSHST   | DSB OSHST   ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.oshsts.t
$KIT_WRAP ./2+2W+dsb.oshsts.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.oshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.st+dmb.sy
"barrier test: 2+2W, P0 dsb.st, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ST      | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.st+dmb.sy.t
$KIT_WRAP ./2+2W+dsb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.sts
"barrier test: 2+2W, P0 dsb.st, P1 dsb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ST      | DSB ST      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.sts.t
$KIT_WRAP ./2+2W+dsb.sts.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.sy+dmb.sy
"barrier test: 2+2W, P0 dsb.sy, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB SY      | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.sy+dmb.sy.t
$KIT_WRAP ./2+2W+dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dsb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+dsb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dsb.sys
"barrier test: 2+2W, P0 dsb.sy, P1 dsb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB SY      | DSB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+dsb.sys.t
$KIT_WRAP ./2+2W+dsb.sys.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dsb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+isb+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+isb+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+isb+dmb.sy
"barrier test: 2+2W, P0 isb, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 ISB         | DMB SY      ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+isb+dmb.sy.t
$KIT_WRAP ./2+2W+isb+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+isb+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+isbs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+isbs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+isbs
"barrier test: 2+2W, P0 isb, P1 isb"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 ISB         | ISB         ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+isbs.t
$KIT_WRAP ./2+2W+isbs.exe -q $LITMUSOPTS || echo "KIT: 2+2W+isbs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/2+2W+pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+pos
"barrier test: 2+2W, P0 no barrier, P1 no barrier"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 MOV W4,#2   | MOV W4,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 STR W4,[X2] | STR W4,[X2] ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+pos.t
$KIT_WRAP ./2+2W+pos.exe -q $LITMUSOPTS || echo "KIT: 2+2W+pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ish+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.ish+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ish+dmb.sy
"barrier test: MP, P0 dmb.ish, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB ISH     | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.ish+dmb.sy.t
$KIT_WRAP ./MP+dmb.ish+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ish+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ishld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.ishld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ishld+dmb.sy
"barrier test: MP, P0 dmb.ishld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB ISHLD   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.ishld+dmb.sy.t
$KIT_WRAP ./MP+dmb.ishld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ishld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ishlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.ishlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ishlds
"barrier test: MP, P0 dmb.ishld, P1 dmb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB ISHLD   ;
 DMB ISHLD   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.ishlds.t
$KIT_WRAP ./MP+dmb.ishlds.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ishlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ishs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.ishs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ishs
"barrier test: MP, P0 dmb.ish, P1 dmb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB ISH     ;
 DMB ISH     | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.ishs.t
$KIT_WRAP ./MP+dmb.ishs.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ishs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ishst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.ishst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ishst+dmb.sy
"barrier test: MP, P0 dmb.ishst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB ISHST   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.ishst+dmb.sy.t
$KIT_WRAP ./MP+dmb.ishst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ishst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ishsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.ishsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ishsts
"barrier test: MP, P0 dmb.ishst, P1 dmb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB ISHST   ;
 DMB ISHST   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.ishsts.t
$KIT_WRAP ./MP+dmb.ishsts.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ishsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.ld+dmb.sy
"barrier test: MP, P0 dmb.ld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB LD      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.ld+dmb.sy.t
$KIT_WRAP ./MP+dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.lds
"barrier test: MP, P0 dmb.ld, P1 dmb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB LD      ;
 DMB LD      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.lds.t
$KIT_WRAP ./MP+dmb.lds.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.nsh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.nsh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.nsh+dmb.sy
"barrier test: MP, P0 dmb.nsh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB NSH     | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.nsh+dmb.sy.t
$KIT_WRAP ./MP+dmb.nsh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.nsh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.nshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.nshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.nshld+dmb.sy
"barrier test: MP, P0 dmb.nshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB NSHLD   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.nshld+dmb.sy.t
$KIT_WRAP ./MP+dmb.nshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.nshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.nshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.nshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.nshlds
"barrier test: MP, P0 dmb.nshld, P1 dmb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB NSHLD   ;
 DMB NSHLD   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.nshlds.t
$KIT_WRAP ./MP+dmb.nshlds.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.nshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.nshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.nshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.nshs
"barrier test: MP, P0 dmb.nsh, P1 dmb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB NSH     ;
 DMB NSH     | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.nshs.t
$KIT_WRAP ./MP+dmb.nshs.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.nshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.nshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.nshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.nshst+dmb.sy
"barrier test: MP, P0 dmb.nshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB NSHST   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.nshst+dmb.sy.t
$KIT_WRAP ./MP+dmb.nshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.nshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.nshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.nshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.nshsts
"barrier test: MP, P0 dmb.nshst, P1 dmb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB NSHST   ;
 DMB NSHST   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.nshsts.t
$KIT_WRAP ./MP+dmb.nshsts.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.nshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.osh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.osh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.osh+dmb.sy
"barrier test: MP, P0 dmb.osh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB OSH     | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.osh+dmb.sy.t
$KIT_WRAP ./MP+dmb.osh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.osh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.oshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.oshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.oshld+dmb.sy
"barrier test: MP, P0 dmb.oshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB OSHLD   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.oshld+dmb.sy.t
$KIT_WRAP ./MP+dmb.oshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.oshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.oshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.oshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.oshlds
"barrier test: MP, P0 dmb.oshld, P1 dmb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB OSHLD   ;
 DMB OSHLD   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.oshlds.t
$KIT_WRAP ./MP+dmb.oshlds.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.oshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.oshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.oshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.oshs
"barrier test: MP, P0 dmb.osh, P1 dmb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB OSH     ;
 DMB OSH     | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.oshs.t
$KIT_WRAP ./MP+dmb.oshs.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.oshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.oshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.oshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.oshst+dmb.sy
"barrier test: MP, P0 dmb.oshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB OSHST   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.oshst+dmb.sy.t
$KIT_WRAP ./MP+dmb.oshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.oshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.oshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.oshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.oshsts
"barrier test: MP, P0 dmb.oshst, P1 dmb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB OSHST   ;
 DMB OSHST   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.oshsts.t
$KIT_WRAP ./MP+dmb.oshsts.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.oshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+dmb.sy
"barrier test: MP, P0 dmb.st, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB ST      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.st+dmb.sy.t
$KIT_WRAP ./MP+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sts
"barrier test: MP, P0 dmb.st, P1 dmb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB ST      ;
 DMB ST      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sts.t
$KIT_WRAP ./MP+dmb.sts.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.ish.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dmb.ish.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.ish
"barrier test: MP, P0 dmb.sy, P1 dmb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB ISH     ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.ish.t
$KIT_WRAP ./MP+dmb.sy+dmb.ish.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.ish.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.ishld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dmb.ishld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.ishld
"barrier test: MP, P0 dmb.sy, P1 dmb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB ISHLD   ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.ishld.t
$KIT_WRAP ./MP+dmb.sy+dmb.ishld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.ishld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.ishst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dmb.ishst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.ishst
"barrier test: MP, P0 dmb.sy, P1 dmb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB ISHST   ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.ishst.t
$KIT_WRAP ./MP+dmb.sy+dmb.ishst.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.ishst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.ld
"barrier test: MP, P0 dmb.sy, P1 dmb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB LD      ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.nsh.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dmb.nsh.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.nsh
"barrier test: MP, P0 dmb.sy, P1 dmb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB NSH     ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.nsh.t
$KIT_WRAP ./MP+dmb.sy+dmb.nsh.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.nsh.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.nshld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dmb.nshld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.nshld
"barrier test: MP, P0 dmb.sy, P1 dmb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB NSHLD   ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.nshld.t
$KIT_WRAP ./MP+dmb.sy+dmb.nshld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.nshld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.nshst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dmb.nshst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.nshst
"barrier test: MP, P0 dmb.sy, P1 dmb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB NSHST   ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.nshst.t
$KIT_WRAP ./MP+dmb.sy+dmb.nshst.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.nshst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.osh.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dmb.osh.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.osh
"barrier test: MP, P0 dmb.sy, P1 dmb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB OSH     ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.osh.t
$KIT_WRAP ./MP+dmb.sy+dmb.osh.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.osh.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.oshld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dmb.oshld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.oshld
"barrier test: MP, P0 dmb.sy, P1 dmb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB OSHLD   ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.oshld.t
$KIT_WRAP ./MP+dmb.sy+dmb.oshld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.oshld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.oshst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dmb.oshst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.oshst
"barrier test: MP, P0 dmb.sy, P1 dmb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB OSHST   ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.oshst.t
$KIT_WRAP ./MP+dmb.sy+dmb.oshst.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.oshst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.st
"barrier test: MP, P0 dmb.sy, P1 dmb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB ST      ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.st.t
$KIT_WRAP ./MP+dmb.sy+dmb.st.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dsb.ish.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dsb.ish.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dsb.ish
"barrier test: MP, P0 dmb.sy, P1 dsb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB ISH     ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dsb.ish.t
$KIT_WRAP ./MP+dmb.sy+dsb.ish.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dsb.ish.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dsb.ishld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dsb.ishld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dsb.ishld
"barrier test: MP, P0 dmb.sy, P1 dsb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB ISHLD   ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dsb.ishld.t
$KIT_WRAP ./MP+dmb.sy+dsb.ishld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dsb.ishld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dsb.ishst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dsb.ishst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dsb.ishst
"barrier test: MP, P0 dmb.sy, P1 dsb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB ISHST   ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dsb.ishst.t
$KIT_WRAP ./MP+dmb.sy+dsb.ishst.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dsb.ishst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dsb.ld
"barrier test: MP, P0 dmb.sy, P1 dsb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB LD      ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dsb.ld.t
$KIT_WRAP ./MP+dmb.sy+dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dsb.nsh.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dsb.nsh.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dsb.nsh
"barrier test: MP, P0 dmb.sy, P1 dsb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB NSH     ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dsb.nsh.t
$KIT_WRAP ./MP+dmb.sy+dsb.nsh.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dsb.nsh.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dsb.nshld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dsb.nshld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dsb.nshld
"barrier test: MP, P0 dmb.sy, P1 dsb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB NSHLD   ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dsb.nshld.t
$KIT_WRAP ./MP+dmb.sy+dsb.nshld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dsb.nshld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dsb.nshst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dsb.nshst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dsb.nshst
"barrier test: MP, P0 dmb.sy, P1 dsb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB NSHST   ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dsb.nshst.t
$KIT_WRAP ./MP+dmb.sy+dsb.nshst.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dsb.nshst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dsb.osh.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dsb.osh.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dsb.osh
"barrier test: MP, P0 dmb.sy, P1 dsb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB OSH     ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dsb.osh.t
$KIT_WRAP ./MP+dmb.sy+dsb.osh.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dsb.osh.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dsb.oshld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dsb.oshld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dsb.oshld
"barrier test: MP, P0 dmb.sy, P1 dsb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB OSHLD   ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dsb.oshld.t
$KIT_WRAP ./MP+dmb.sy+dsb.oshld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dsb.oshld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dsb.oshst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dsb.oshst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dsb.oshst
"barrier test: MP, P0 dmb.sy, P1 dsb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB OSHST   ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dsb.oshst.t
$KIT_WRAP ./MP+dmb.sy+dsb.oshst.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dsb.oshst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dsb.st
"barrier test: MP, P0 dmb.sy, P1 dsb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB ST      ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dsb.st.t
$KIT_WRAP ./MP+dmb.sy+dsb.st.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dsb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dsb.sy
"barrier test: MP, P0 dmb.sy, P1 dsb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB SY      ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dsb.sy.t
$KIT_WRAP ./MP+dmb.sy+dsb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+isb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sy+isb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+isb
"barrier test: MP, P0 dmb.sy, P1 isb"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | ISB         ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+isb.t
$KIT_WRAP ./MP+dmb.sy+isb.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+isb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sys
"barrier test: MP, P0 dmb.sy, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sys.t
$KIT_WRAP ./MP+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.ish+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.ish+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.ish+dmb.sy
"barrier test: MP, P0 dsb.ish, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DSB ISH     | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.ish+dmb.sy.t
$KIT_WRAP ./MP+dsb.ish+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.ish+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.ishld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.ishld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.ishld+dmb.sy
"barrier test: MP, P0 dsb.ishld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DSB ISHLD   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.ishld+dmb.sy.t
$KIT_WRAP ./MP+dsb.ishld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.ishld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.ishlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.ishlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.ishlds
"barrier test: MP, P0 dsb.ishld, P1 dsb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB ISHLD   ;
 DSB ISHLD   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.ishlds.t
$KIT_WRAP ./MP+dsb.ishlds.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.ishlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.ishs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.ishs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.ishs
"barrier test: MP, P0 dsb.ish, P1 dsb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB ISH     ;
 DSB ISH     | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.ishs.t
$KIT_WRAP ./MP+dsb.ishs.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.ishs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.ishst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.ishst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.ishst+dmb.sy
"barrier test: MP, P0 dsb.ishst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DSB ISHST   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.ishst+dmb.sy.t
$KIT_WRAP ./MP+dsb.ishst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.ishst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.ishsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.ishsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.ishsts
"barrier test: MP, P0 dsb.ishst, P1 dsb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB ISHST   ;
 DSB ISHST   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.ishsts.t
$KIT_WRAP ./MP+dsb.ishsts.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.ishsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.ld+dmb.sy
"barrier test: MP, P0 dsb.ld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DSB LD      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.ld+dmb.sy.t
$KIT_WRAP ./MP+dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.lds
"barrier test: MP, P0 dsb.ld, P1 dsb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB LD      ;
 DSB LD      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.lds.t
$KIT_WRAP ./MP+dsb.lds.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.nsh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.nsh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.nsh+dmb.sy
"barrier test: MP, P0 dsb.nsh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DSB NSH     | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.nsh+dmb.sy.t
$KIT_WRAP ./MP+dsb.nsh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.nsh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.nshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.nshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.nshld+dmb.sy
"barrier test: MP, P0 dsb.nshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DSB NSHLD   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.nshld+dmb.sy.t
$KIT_WRAP ./MP+dsb.nshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.nshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.nshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.nshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.nshlds
"barrier test: MP, P0 dsb.nshld, P1 dsb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB NSHLD   ;
 DSB NSHLD   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.nshlds.t
$KIT_WRAP ./MP+dsb.nshlds.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.nshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.nshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.nshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.nshs
"barrier test: MP, P0 dsb.nsh, P1 dsb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB NSH     ;
 DSB NSH     | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.nshs.t
$KIT_WRAP ./MP+dsb.nshs.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.nshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.nshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.nshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.nshst+dmb.sy
"barrier test: MP, P0 dsb.nshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DSB NSHST   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.nshst+dmb.sy.t
$KIT_WRAP ./MP+dsb.nshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.nshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.nshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.nshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.nshsts
"barrier test: MP, P0 dsb.nshst, P1 dsb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB NSHST   ;
 DSB NSHST   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.nshsts.t
$KIT_WRAP ./MP+dsb.nshsts.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.nshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.osh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.osh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.osh+dmb.sy
"barrier test: MP, P0 dsb.osh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DSB OSH     | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.osh+dmb.sy.t
$KIT_WRAP ./MP+dsb.osh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.osh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.oshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.oshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.oshld+dmb.sy
"barrier test: MP, P0 dsb.oshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DSB OSHLD   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.oshld+dmb.sy.t
$KIT_WRAP ./MP+dsb.oshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.oshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.oshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.oshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.oshlds
"barrier test: MP, P0 dsb.oshld, P1 dsb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB OSHLD   ;
 DSB OSHLD   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.oshlds.t
$KIT_WRAP ./MP+dsb.oshlds.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.oshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.oshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.oshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.oshs
"barrier test: MP, P0 dsb.osh, P1 dsb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB OSH     ;
 DSB OSH     | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.oshs.t
$KIT_WRAP ./MP+dsb.oshs.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.oshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.oshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.oshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.oshst+dmb.sy
"barrier test: MP, P0 dsb.oshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DSB OSHST   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.oshst+dmb.sy.t
$KIT_WRAP ./MP+dsb.oshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.oshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.oshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.oshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.oshsts
"barrier test: MP, P0 dsb.oshst, P1 dsb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB OSHST   ;
 DSB OSHST   | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.oshsts.t
$KIT_WRAP ./MP+dsb.oshsts.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.oshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.st+dmb.sy
"barrier test: MP, P0 dsb.st, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DSB ST      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.st+dmb.sy.t
$KIT_WRAP ./MP+dsb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.sts
"barrier test: MP, P0 dsb.st, P1 dsb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB ST      ;
 DSB ST      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.sts.t
$KIT_WRAP ./MP+dsb.sts.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.sy+dmb.sy
"barrier test: MP, P0 dsb.sy, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DSB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.sy+dmb.sy.t
$KIT_WRAP ./MP+dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dsb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+dsb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dsb.sys
"barrier test: MP, P0 dsb.sy, P1 dsb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DSB SY      ;
 DSB SY      | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dsb.sys.t
$KIT_WRAP ./MP+dsb.sys.exe -q $LITMUSOPTS || echo "KIT: MP+dsb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+isb+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+isb+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+isb+dmb.sy
"barrier test: MP, P0 isb, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 ISB         | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+isb+dmb.sy.t
$KIT_WRAP ./MP+isb+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+isb+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+isbs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+isbs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+isbs
"barrier test: MP, P0 isb, P1 isb"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | ISB         ;
 ISB         | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+isbs.t
$KIT_WRAP ./MP+isbs.exe -q $LITMUSOPTS || echo "KIT: MP+isbs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/MP+pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+pos
"barrier test: MP, P0 no barrier, P1 no barrier"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | LDR W3,[X2] ;
 STR W0,[X2] |             ;

exists (1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+pos.t
$KIT_WRAP ./MP+pos.exe -q $LITMUSOPTS || echo "KIT: MP+pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ish+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.ish+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ish+dmb.sy
"barrier test: R, P0 dmb.ish, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISH     | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.ish+dmb.sy.t
$KIT_WRAP ./R+dmb.ish+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ish+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ishld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.ishld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ishld+dmb.sy
"barrier test: R, P0 dmb.ishld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISHLD   | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.ishld+dmb.sy.t
$KIT_WRAP ./R+dmb.ishld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ishld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ishlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.ishlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ishlds
"barrier test: R, P0 dmb.ishld, P1 dmb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISHLD   | DMB ISHLD   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.ishlds.t
$KIT_WRAP ./R+dmb.ishlds.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ishlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ishs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.ishs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ishs
"barrier test: R, P0 dmb.ish, P1 dmb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISH     | DMB ISH     ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.ishs.t
$KIT_WRAP ./R+dmb.ishs.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ishs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ishst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.ishst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ishst+dmb.sy
"barrier test: R, P0 dmb.ishst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISHST   | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.ishst+dmb.sy.t
$KIT_WRAP ./R+dmb.ishst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ishst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ishsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.ishsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ishsts
"barrier test: R, P0 dmb.ishst, P1 dmb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISHST   | DMB ISHST   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.ishsts.t
$KIT_WRAP ./R+dmb.ishsts.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ishsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.ld+dmb.sy
"barrier test: R, P0 dmb.ld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB LD      | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.ld+dmb.sy.t
$KIT_WRAP ./R+dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.lds
"barrier test: R, P0 dmb.ld, P1 dmb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB LD      | DMB LD      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.lds.t
$KIT_WRAP ./R+dmb.lds.exe -q $LITMUSOPTS || echo "KIT: R+dmb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.nsh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.nsh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.nsh+dmb.sy
"barrier test: R, P0 dmb.nsh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSH     | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.nsh+dmb.sy.t
$KIT_WRAP ./R+dmb.nsh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.nsh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.nshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.nshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.nshld+dmb.sy
"barrier test: R, P0 dmb.nshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSHLD   | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.nshld+dmb.sy.t
$KIT_WRAP ./R+dmb.nshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.nshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.nshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.nshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.nshlds
"barrier test: R, P0 dmb.nshld, P1 dmb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSHLD   | DMB NSHLD   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.nshlds.t
$KIT_WRAP ./R+dmb.nshlds.exe -q $LITMUSOPTS || echo "KIT: R+dmb.nshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.nshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.nshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.nshs
"barrier test: R, P0 dmb.nsh, P1 dmb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSH     | DMB NSH     ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.nshs.t
$KIT_WRAP ./R+dmb.nshs.exe -q $LITMUSOPTS || echo "KIT: R+dmb.nshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.nshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.nshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.nshst+dmb.sy
"barrier test: R, P0 dmb.nshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSHST   | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.nshst+dmb.sy.t
$KIT_WRAP ./R+dmb.nshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.nshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.nshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.nshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.nshsts
"barrier test: R, P0 dmb.nshst, P1 dmb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSHST   | DMB NSHST   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.nshsts.t
$KIT_WRAP ./R+dmb.nshsts.exe -q $LITMUSOPTS || echo "KIT: R+dmb.nshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.osh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.osh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.osh+dmb.sy
"barrier test: R, P0 dmb.osh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSH     | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.osh+dmb.sy.t
$KIT_WRAP ./R+dmb.osh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.osh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.oshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.oshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.oshld+dmb.sy
"barrier test: R, P0 dmb.oshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSHLD   | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.oshld+dmb.sy.t
$KIT_WRAP ./R+dmb.oshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.oshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.oshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.oshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.oshlds
"barrier test: R, P0 dmb.oshld, P1 dmb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSHLD   | DMB OSHLD   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.oshlds.t
$KIT_WRAP ./R+dmb.oshlds.exe -q $LITMUSOPTS || echo "KIT: R+dmb.oshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.oshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.oshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.oshs
"barrier test: R, P0 dmb.osh, P1 dmb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSH     | DMB OSH     ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.oshs.t
$KIT_WRAP ./R+dmb.oshs.exe -q $LITMUSOPTS || echo "KIT: R+dmb.oshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.oshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.oshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.oshst+dmb.sy
"barrier test: R, P0 dmb.oshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSHST   | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.oshst+dmb.sy.t
$KIT_WRAP ./R+dmb.oshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.oshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.oshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.oshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.oshsts
"barrier test: R, P0 dmb.oshst, P1 dmb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSHST   | DMB OSHST   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.oshsts.t
$KIT_WRAP ./R+dmb.oshsts.exe -q $LITMUSOPTS || echo "KIT: R+dmb.oshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.st+dmb.sy
"barrier test: R, P0 dmb.st, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ST      | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.st+dmb.sy.t
$KIT_WRAP ./R+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sts
"barrier test: R, P0 dmb.st, P1 dmb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ST      | DMB ST      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sts.t
$KIT_WRAP ./R+dmb.sts.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.ish.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dmb.ish.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.ish
"barrier test: R, P0 dmb.sy, P1 dmb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB ISH     ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.ish.t
$KIT_WRAP ./R+dmb.sy+dmb.ish.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.ish.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.ishld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dmb.ishld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.ishld
"barrier test: R, P0 dmb.sy, P1 dmb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB ISHLD   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.ishld.t
$KIT_WRAP ./R+dmb.sy+dmb.ishld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.ishld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.ishst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dmb.ishst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.ishst
"barrier test: R, P0 dmb.sy, P1 dmb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB ISHST   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.ishst.t
$KIT_WRAP ./R+dmb.sy+dmb.ishst.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.ishst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.ld
"barrier test: R, P0 dmb.sy, P1 dmb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB LD      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.ld.t
$KIT_WRAP ./R+dmb.sy+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.nsh.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dmb.nsh.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.nsh
"barrier test: R, P0 dmb.sy, P1 dmb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB NSH     ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.nsh.t
$KIT_WRAP ./R+dmb.sy+dmb.nsh.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.nsh.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.nshld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dmb.nshld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.nshld
"barrier test: R, P0 dmb.sy, P1 dmb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB NSHLD   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.nshld.t
$KIT_WRAP ./R+dmb.sy+dmb.nshld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.nshld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.nshst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dmb.nshst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.nshst
"barrier test: R, P0 dmb.sy, P1 dmb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB NSHST   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.nshst.t
$KIT_WRAP ./R+dmb.sy+dmb.nshst.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.nshst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.osh.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dmb.osh.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.osh
"barrier test: R, P0 dmb.sy, P1 dmb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB OSH     ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.osh.t
$KIT_WRAP ./R+dmb.sy+dmb.osh.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.osh.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.oshld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dmb.oshld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.oshld
"barrier test: R, P0 dmb.sy, P1 dmb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB OSHLD   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.oshld.t
$KIT_WRAP ./R+dmb.sy+dmb.oshld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.oshld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.oshst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dmb.oshst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.oshst
"barrier test: R, P0 dmb.sy, P1 dmb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB OSHST   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.oshst.t
$KIT_WRAP ./R+dmb.sy+dmb.oshst.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.oshst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.st
"barrier test: R, P0 dmb.sy, P1 dmb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB ST      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.st.t
$KIT_WRAP ./R+dmb.sy+dmb.st.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dsb.ish.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dsb.ish.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dsb.ish
"barrier test: R, P0 dmb.sy, P1 dsb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DSB ISH     ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dsb.ish.t
$KIT_WRAP ./R+dmb.sy+dsb.ish.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dsb.ish.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dsb.ishld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dsb.ishld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dsb.ishld
"barrier test: R, P0 dmb.sy, P1 dsb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DSB ISHLD   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dsb.ishld.t
$KIT_WRAP ./R+dmb.sy+dsb.ishld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dsb.ishld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dsb.ishst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dsb.ishst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dsb.ishst
"barrier test: R, P0 dmb.sy, P1 dsb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DSB ISHST   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dsb.ishst.t
$KIT_WRAP ./R+dmb.sy+dsb.ishst.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dsb.ishst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dsb.ld
"barrier test: R, P0 dmb.sy, P1 dsb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DSB LD      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dsb.ld.t
$KIT_WRAP ./R+dmb.sy+dsb.ld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dsb.nsh.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dsb.nsh.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dsb.nsh
"barrier test: R, P0 dmb.sy, P1 dsb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DSB NSH     ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dsb.nsh.t
$KIT_WRAP ./R+dmb.sy+dsb.nsh.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dsb.nsh.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dsb.nshld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dsb.nshld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dsb.nshld
"barrier test: R, P0 dmb.sy, P1 dsb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DSB NSHLD   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dsb.nshld.t
$KIT_WRAP ./R+dmb.sy+dsb.nshld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dsb.nshld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dsb.nshst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dsb.nshst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dsb.nshst
"barrier test: R, P0 dmb.sy, P1 dsb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DSB NSHST   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dsb.nshst.t
$KIT_WRAP ./R+dmb.sy+dsb.nshst.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dsb.nshst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dsb.osh.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dsb.osh.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dsb.osh
"barrier test: R, P0 dmb.sy, P1 dsb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DSB OSH     ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dsb.osh.t
$KIT_WRAP ./R+dmb.sy+dsb.osh.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dsb.osh.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dsb.oshld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dsb.oshld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dsb.oshld
"barrier test: R, P0 dmb.sy, P1 dsb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DSB OSHLD   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dsb.oshld.t
$KIT_WRAP ./R+dmb.sy+dsb.oshld.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dsb.oshld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dsb.oshst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dsb.oshst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dsb.oshst
"barrier test: R, P0 dmb.sy, P1 dsb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DSB OSHST   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dsb.oshst.t
$KIT_WRAP ./R+dmb.sy+dsb.oshst.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dsb.oshst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dsb.st
"barrier test: R, P0 dmb.sy, P1 dsb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DSB ST      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dsb.st.t
$KIT_WRAP ./R+dmb.sy+dsb.st.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dsb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dsb.sy
"barrier test: R, P0 dmb.sy, P1 dsb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DSB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+dsb.sy.t
$KIT_WRAP ./R+dmb.sy+dsb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+isb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sy+isb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+isb
"barrier test: R, P0 dmb.sy, P1 isb"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | ISB         ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+isb.t
$KIT_WRAP ./R+dmb.sy+isb.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+isb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sys
"barrier test: R, P0 dmb.sy, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sys.t
$KIT_WRAP ./R+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.ish+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.ish+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.ish+dmb.sy
"barrier test: R, P0 dsb.ish, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISH     | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.ish+dmb.sy.t
$KIT_WRAP ./R+dsb.ish+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.ish+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.ishld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.ishld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.ishld+dmb.sy
"barrier test: R, P0 dsb.ishld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISHLD   | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.ishld+dmb.sy.t
$KIT_WRAP ./R+dsb.ishld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.ishld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.ishlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.ishlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.ishlds
"barrier test: R, P0 dsb.ishld, P1 dsb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISHLD   | DSB ISHLD   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.ishlds.t
$KIT_WRAP ./R+dsb.ishlds.exe -q $LITMUSOPTS || echo "KIT: R+dsb.ishlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.ishs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.ishs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.ishs
"barrier test: R, P0 dsb.ish, P1 dsb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISH     | DSB ISH     ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.ishs.t
$KIT_WRAP ./R+dsb.ishs.exe -q $LITMUSOPTS || echo "KIT: R+dsb.ishs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.ishst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.ishst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.ishst+dmb.sy
"barrier test: R, P0 dsb.ishst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISHST   | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.ishst+dmb.sy.t
$KIT_WRAP ./R+dsb.ishst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.ishst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.ishsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.ishsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.ishsts
"barrier test: R, P0 dsb.ishst, P1 dsb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISHST   | DSB ISHST   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.ishsts.t
$KIT_WRAP ./R+dsb.ishsts.exe -q $LITMUSOPTS || echo "KIT: R+dsb.ishsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.ld+dmb.sy
"barrier test: R, P0 dsb.ld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB LD      | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.ld+dmb.sy.t
$KIT_WRAP ./R+dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.lds
"barrier test: R, P0 dsb.ld, P1 dsb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB LD      | DSB LD      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.lds.t
$KIT_WRAP ./R+dsb.lds.exe -q $LITMUSOPTS || echo "KIT: R+dsb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.nsh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.nsh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.nsh+dmb.sy
"barrier test: R, P0 dsb.nsh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSH     | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.nsh+dmb.sy.t
$KIT_WRAP ./R+dsb.nsh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.nsh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.nshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.nshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.nshld+dmb.sy
"barrier test: R, P0 dsb.nshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSHLD   | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.nshld+dmb.sy.t
$KIT_WRAP ./R+dsb.nshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.nshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.nshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.nshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.nshlds
"barrier test: R, P0 dsb.nshld, P1 dsb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSHLD   | DSB NSHLD   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.nshlds.t
$KIT_WRAP ./R+dsb.nshlds.exe -q $LITMUSOPTS || echo "KIT: R+dsb.nshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.nshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.nshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.nshs
"barrier test: R, P0 dsb.nsh, P1 dsb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSH     | DSB NSH     ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.nshs.t
$KIT_WRAP ./R+dsb.nshs.exe -q $LITMUSOPTS || echo "KIT: R+dsb.nshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.nshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.nshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.nshst+dmb.sy
"barrier test: R, P0 dsb.nshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSHST   | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.nshst+dmb.sy.t
$KIT_WRAP ./R+dsb.nshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.nshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.nshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.nshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.nshsts
"barrier test: R, P0 dsb.nshst, P1 dsb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSHST   | DSB NSHST   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.nshsts.t
$KIT_WRAP ./R+dsb.nshsts.exe -q $LITMUSOPTS || echo "KIT: R+dsb.nshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.osh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.osh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.osh+dmb.sy
"barrier test: R, P0 dsb.osh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSH     | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.osh+dmb.sy.t
$KIT_WRAP ./R+dsb.osh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.osh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.oshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.oshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.oshld+dmb.sy
"barrier test: R, P0 dsb.oshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSHLD   | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.oshld+dmb.sy.t
$KIT_WRAP ./R+dsb.oshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.oshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.oshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.oshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.oshlds
"barrier test: R, P0 dsb.oshld, P1 dsb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSHLD   | DSB OSHLD   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.oshlds.t
$KIT_WRAP ./R+dsb.oshlds.exe -q $LITMUSOPTS || echo "KIT: R+dsb.oshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.oshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.oshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.oshs
"barrier test: R, P0 dsb.osh, P1 dsb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSH     | DSB OSH     ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.oshs.t
$KIT_WRAP ./R+dsb.oshs.exe -q $LITMUSOPTS || echo "KIT: R+dsb.oshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.oshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.oshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.oshst+dmb.sy
"barrier test: R, P0 dsb.oshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSHST   | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.oshst+dmb.sy.t
$KIT_WRAP ./R+dsb.oshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.oshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.oshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.oshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.oshsts
"barrier test: R, P0 dsb.oshst, P1 dsb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSHST   | DSB OSHST   ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.oshsts.t
$KIT_WRAP ./R+dsb.oshsts.exe -q $LITMUSOPTS || echo "KIT: R+dsb.oshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.st+dmb.sy
"barrier test: R, P0 dsb.st, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ST      | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.st+dmb.sy.t
$KIT_WRAP ./R+dsb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.sts
"barrier test: R, P0 dsb.st, P1 dsb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ST      | DSB ST      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.sts.t
$KIT_WRAP ./R+dsb.sts.exe -q $LITMUSOPTS || echo "KIT: R+dsb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.sy+dmb.sy
"barrier test: R, P0 dsb.sy, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB SY      | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.sy+dmb.sy.t
$KIT_WRAP ./R+dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+dsb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.sys
"barrier test: R, P0 dsb.sy, P1 dsb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB SY      | DSB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dsb.sys.t
$KIT_WRAP ./R+dsb.sys.exe -q $LITMUSOPTS || echo "KIT: R+dsb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+isb+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+isb+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+isb+dmb.sy
"barrier test: R, P0 isb, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 ISB         | DMB SY      ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+isb+dmb.sy.t
$KIT_WRAP ./R+isb+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+isb+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+isbs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+isbs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+isbs
"barrier test: R, P0 isb, P1 isb"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 ISB         | ISB         ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+isbs.t
$KIT_WRAP ./R+isbs.exe -q $LITMUSOPTS || echo "KIT: R+isbs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/R+pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+pos
"barrier test: R, P0 no barrier, P1 no barrier"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 STR W0,[X2] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+pos.t
$KIT_WRAP ./R+pos.exe -q $LITMUSOPTS || echo "KIT: R+pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ish+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.ish+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ish+dmb.sy
"barrier test: S, P0 dmb.ish, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB ISH     | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ish+dmb.sy.t
$KIT_WRAP ./S+dmb.ish+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ish+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ishld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.ishld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ishld+dmb.sy
"barrier test: S, P0 dmb.ishld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB ISHLD   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ishld+dmb.sy.t
$KIT_WRAP ./S+dmb.ishld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ishld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ishlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.ishlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ishlds
"barrier test: S, P0 dmb.ishld, P1 dmb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB ISHLD   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB ISHLD   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ishlds.t
$KIT_WRAP ./S+dmb.ishlds.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ishlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ishs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.ishs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ishs
"barrier test: S, P0 dmb.ish, P1 dmb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB ISH     ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB ISH     | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ishs.t
$KIT_WRAP ./S+dmb.ishs.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ishs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ishst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.ishst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ishst+dmb.sy
"barrier test: S, P0 dmb.ishst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB ISHST   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ishst+dmb.sy.t
$KIT_WRAP ./S+dmb.ishst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ishst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ishsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.ishsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ishsts
"barrier test: S, P0 dmb.ishst, P1 dmb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB ISHST   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB ISHST   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ishsts.t
$KIT_WRAP ./S+dmb.ishsts.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ishsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.ld+dmb.sy
"barrier test: S, P0 dmb.ld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB LD      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.ld+dmb.sy.t
$KIT_WRAP ./S+dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.lds
"barrier test: S, P0 dmb.ld, P1 dmb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB LD      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB LD      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.lds.t
$KIT_WRAP ./S+dmb.lds.exe -q $LITMUSOPTS || echo "KIT: S+dmb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.nsh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.nsh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.nsh+dmb.sy
"barrier test: S, P0 dmb.nsh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB NSH     | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.nsh+dmb.sy.t
$KIT_WRAP ./S+dmb.nsh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.nsh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.nshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.nshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.nshld+dmb.sy
"barrier test: S, P0 dmb.nshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB NSHLD   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.nshld+dmb.sy.t
$KIT_WRAP ./S+dmb.nshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.nshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.nshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.nshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.nshlds
"barrier test: S, P0 dmb.nshld, P1 dmb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB NSHLD   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB NSHLD   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.nshlds.t
$KIT_WRAP ./S+dmb.nshlds.exe -q $LITMUSOPTS || echo "KIT: S+dmb.nshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.nshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.nshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.nshs
"barrier test: S, P0 dmb.nsh, P1 dmb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB NSH     ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB NSH     | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.nshs.t
$KIT_WRAP ./S+dmb.nshs.exe -q $LITMUSOPTS || echo "KIT: S+dmb.nshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.nshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.nshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.nshst+dmb.sy
"barrier test: S, P0 dmb.nshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB NSHST   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.nshst+dmb.sy.t
$KIT_WRAP ./S+dmb.nshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.nshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.nshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.nshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.nshsts
"barrier test: S, P0 dmb.nshst, P1 dmb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB NSHST   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB NSHST   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.nshsts.t
$KIT_WRAP ./S+dmb.nshsts.exe -q $LITMUSOPTS || echo "KIT: S+dmb.nshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.osh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.osh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.osh+dmb.sy
"barrier test: S, P0 dmb.osh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB OSH     | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.osh+dmb.sy.t
$KIT_WRAP ./S+dmb.osh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.osh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.oshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.oshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.oshld+dmb.sy
"barrier test: S, P0 dmb.oshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB OSHLD   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.oshld+dmb.sy.t
$KIT_WRAP ./S+dmb.oshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.oshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.oshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.oshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.oshlds
"barrier test: S, P0 dmb.oshld, P1 dmb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB OSHLD   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB OSHLD   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.oshlds.t
$KIT_WRAP ./S+dmb.oshlds.exe -q $LITMUSOPTS || echo "KIT: S+dmb.oshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.oshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.oshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.oshs
"barrier test: S, P0 dmb.osh, P1 dmb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB OSH     ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB OSH     | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.oshs.t
$KIT_WRAP ./S+dmb.oshs.exe -q $LITMUSOPTS || echo "KIT: S+dmb.oshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.oshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.oshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.oshst+dmb.sy
"barrier test: S, P0 dmb.oshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB OSHST   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.oshst+dmb.sy.t
$KIT_WRAP ./S+dmb.oshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.oshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.oshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.oshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.oshsts
"barrier test: S, P0 dmb.oshst, P1 dmb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB OSHST   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB OSHST   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.oshsts.t
$KIT_WRAP ./S+dmb.oshsts.exe -q $LITMUSOPTS || echo "KIT: S+dmb.oshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+dmb.sy
"barrier test: S, P0 dmb.st, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB ST      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.st+dmb.sy.t
$KIT_WRAP ./S+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sts
"barrier test: S, P0 dmb.st, P1 dmb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB ST      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB ST      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sts.t
$KIT_WRAP ./S+dmb.sts.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dmb.ish.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dmb.ish.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dmb.ish
"barrier test: S, P0 dmb.sy, P1 dmb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB ISH     ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dmb.ish.t
$KIT_WRAP ./S+dmb.sy+dmb.ish.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dmb.ish.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dmb.ishld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dmb.ishld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dmb.ishld
"barrier test: S, P0 dmb.sy, P1 dmb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB ISHLD   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dmb.ishld.t
$KIT_WRAP ./S+dmb.sy+dmb.ishld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dmb.ishld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dmb.ishst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dmb.ishst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dmb.ishst
"barrier test: S, P0 dmb.sy, P1 dmb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB ISHST   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dmb.ishst.t
$KIT_WRAP ./S+dmb.sy+dmb.ishst.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dmb.ishst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dmb.ld
"barrier test: S, P0 dmb.sy, P1 dmb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB LD      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dmb.ld.t
$KIT_WRAP ./S+dmb.sy+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dmb.nsh.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dmb.nsh.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dmb.nsh
"barrier test: S, P0 dmb.sy, P1 dmb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB NSH     ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dmb.nsh.t
$KIT_WRAP ./S+dmb.sy+dmb.nsh.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dmb.nsh.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dmb.nshld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dmb.nshld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dmb.nshld
"barrier test: S, P0 dmb.sy, P1 dmb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB NSHLD   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dmb.nshld.t
$KIT_WRAP ./S+dmb.sy+dmb.nshld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dmb.nshld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dmb.nshst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dmb.nshst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dmb.nshst
"barrier test: S, P0 dmb.sy, P1 dmb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB NSHST   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dmb.nshst.t
$KIT_WRAP ./S+dmb.sy+dmb.nshst.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dmb.nshst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dmb.osh.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dmb.osh.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dmb.osh
"barrier test: S, P0 dmb.sy, P1 dmb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB OSH     ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dmb.osh.t
$KIT_WRAP ./S+dmb.sy+dmb.osh.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dmb.osh.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dmb.oshld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dmb.oshld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dmb.oshld
"barrier test: S, P0 dmb.sy, P1 dmb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB OSHLD   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dmb.oshld.t
$KIT_WRAP ./S+dmb.sy+dmb.oshld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dmb.oshld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dmb.oshst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dmb.oshst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dmb.oshst
"barrier test: S, P0 dmb.sy, P1 dmb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB OSHST   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dmb.oshst.t
$KIT_WRAP ./S+dmb.sy+dmb.oshst.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dmb.oshst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dmb.st
"barrier test: S, P0 dmb.sy, P1 dmb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB ST      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dmb.st.t
$KIT_WRAP ./S+dmb.sy+dmb.st.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dsb.ish.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dsb.ish.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dsb.ish
"barrier test: S, P0 dmb.sy, P1 dsb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB ISH     ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dsb.ish.t
$KIT_WRAP ./S+dmb.sy+dsb.ish.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dsb.ish.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dsb.ishld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dsb.ishld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dsb.ishld
"barrier test: S, P0 dmb.sy, P1 dsb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB ISHLD   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dsb.ishld.t
$KIT_WRAP ./S+dmb.sy+dsb.ishld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dsb.ishld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dsb.ishst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dsb.ishst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dsb.ishst
"barrier test: S, P0 dmb.sy, P1 dsb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB ISHST   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dsb.ishst.t
$KIT_WRAP ./S+dmb.sy+dsb.ishst.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dsb.ishst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dsb.ld
"barrier test: S, P0 dmb.sy, P1 dsb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB LD      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dsb.ld.t
$KIT_WRAP ./S+dmb.sy+dsb.ld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dsb.nsh.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dsb.nsh.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dsb.nsh
"barrier test: S, P0 dmb.sy, P1 dsb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB NSH     ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dsb.nsh.t
$KIT_WRAP ./S+dmb.sy+dsb.nsh.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dsb.nsh.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dsb.nshld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dsb.nshld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dsb.nshld
"barrier test: S, P0 dmb.sy, P1 dsb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB NSHLD   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dsb.nshld.t
$KIT_WRAP ./S+dmb.sy+dsb.nshld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dsb.nshld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dsb.nshst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dsb.nshst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dsb.nshst
"barrier test: S, P0 dmb.sy, P1 dsb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB NSHST   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dsb.nshst.t
$KIT_WRAP ./S+dmb.sy+dsb.nshst.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dsb.nshst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dsb.osh.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dsb.osh.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dsb.osh
"barrier test: S, P0 dmb.sy, P1 dsb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB OSH     ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dsb.osh.t
$KIT_WRAP ./S+dmb.sy+dsb.osh.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dsb.osh.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dsb.oshld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dsb.oshld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dsb.oshld
"barrier test: S, P0 dmb.sy, P1 dsb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB OSHLD   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dsb.oshld.t
$KIT_WRAP ./S+dmb.sy+dsb.oshld.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dsb.oshld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dsb.oshst.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dsb.oshst.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dsb.oshst
"barrier test: S, P0 dmb.sy, P1 dsb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB OSHST   ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dsb.oshst.t
$KIT_WRAP ./S+dmb.sy+dsb.oshst.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dsb.oshst.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dsb.st
"barrier test: S, P0 dmb.sy, P1 dsb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB ST      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dsb.st.t
$KIT_WRAP ./S+dmb.sy+dsb.st.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dsb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+dsb.sy
"barrier test: S, P0 dmb.sy, P1 dsb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+dsb.sy.t
$KIT_WRAP ./S+dmb.sy+dsb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+isb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sy+isb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+isb
"barrier test: S, P0 dmb.sy, P1 isb"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | ISB         ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+isb.t
$KIT_WRAP ./S+dmb.sy+isb.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+isb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sys
"barrier test: S, P0 dmb.sy, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DMB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sys.t
$KIT_WRAP ./S+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.ish+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.ish+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.ish+dmb.sy
"barrier test: S, P0 dsb.ish, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB ISH     | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.ish+dmb.sy.t
$KIT_WRAP ./S+dsb.ish+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dsb.ish+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.ishld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.ishld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.ishld+dmb.sy
"barrier test: S, P0 dsb.ishld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB ISHLD   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.ishld+dmb.sy.t
$KIT_WRAP ./S+dsb.ishld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dsb.ishld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.ishlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.ishlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.ishlds
"barrier test: S, P0 dsb.ishld, P1 dsb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB ISHLD   ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB ISHLD   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.ishlds.t
$KIT_WRAP ./S+dsb.ishlds.exe -q $LITMUSOPTS || echo "KIT: S+dsb.ishlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.ishs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.ishs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.ishs
"barrier test: S, P0 dsb.ish, P1 dsb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB ISH     ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB ISH     | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.ishs.t
$KIT_WRAP ./S+dsb.ishs.exe -q $LITMUSOPTS || echo "KIT: S+dsb.ishs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.ishst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.ishst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.ishst+dmb.sy
"barrier test: S, P0 dsb.ishst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB ISHST   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.ishst+dmb.sy.t
$KIT_WRAP ./S+dsb.ishst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dsb.ishst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.ishsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.ishsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.ishsts
"barrier test: S, P0 dsb.ishst, P1 dsb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB ISHST   ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB ISHST   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.ishsts.t
$KIT_WRAP ./S+dsb.ishsts.exe -q $LITMUSOPTS || echo "KIT: S+dsb.ishsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.ld+dmb.sy
"barrier test: S, P0 dsb.ld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB LD      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.ld+dmb.sy.t
$KIT_WRAP ./S+dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.lds
"barrier test: S, P0 dsb.ld, P1 dsb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB LD      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB LD      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.lds.t
$KIT_WRAP ./S+dsb.lds.exe -q $LITMUSOPTS || echo "KIT: S+dsb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.nsh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.nsh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.nsh+dmb.sy
"barrier test: S, P0 dsb.nsh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB NSH     | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.nsh+dmb.sy.t
$KIT_WRAP ./S+dsb.nsh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dsb.nsh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.nshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.nshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.nshld+dmb.sy
"barrier test: S, P0 dsb.nshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB NSHLD   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.nshld+dmb.sy.t
$KIT_WRAP ./S+dsb.nshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dsb.nshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.nshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.nshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.nshlds
"barrier test: S, P0 dsb.nshld, P1 dsb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB NSHLD   ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB NSHLD   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.nshlds.t
$KIT_WRAP ./S+dsb.nshlds.exe -q $LITMUSOPTS || echo "KIT: S+dsb.nshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.nshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.nshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.nshs
"barrier test: S, P0 dsb.nsh, P1 dsb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB NSH     ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB NSH     | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.nshs.t
$KIT_WRAP ./S+dsb.nshs.exe -q $LITMUSOPTS || echo "KIT: S+dsb.nshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.nshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.nshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.nshst+dmb.sy
"barrier test: S, P0 dsb.nshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB NSHST   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.nshst+dmb.sy.t
$KIT_WRAP ./S+dsb.nshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dsb.nshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.nshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.nshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.nshsts
"barrier test: S, P0 dsb.nshst, P1 dsb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB NSHST   ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB NSHST   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.nshsts.t
$KIT_WRAP ./S+dsb.nshsts.exe -q $LITMUSOPTS || echo "KIT: S+dsb.nshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.osh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.osh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.osh+dmb.sy
"barrier test: S, P0 dsb.osh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB OSH     | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.osh+dmb.sy.t
$KIT_WRAP ./S+dsb.osh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dsb.osh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.oshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.oshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.oshld+dmb.sy
"barrier test: S, P0 dsb.oshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB OSHLD   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.oshld+dmb.sy.t
$KIT_WRAP ./S+dsb.oshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dsb.oshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.oshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.oshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.oshlds
"barrier test: S, P0 dsb.oshld, P1 dsb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB OSHLD   ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB OSHLD   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.oshlds.t
$KIT_WRAP ./S+dsb.oshlds.exe -q $LITMUSOPTS || echo "KIT: S+dsb.oshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.oshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.oshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.oshs
"barrier test: S, P0 dsb.osh, P1 dsb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB OSH     ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB OSH     | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.oshs.t
$KIT_WRAP ./S+dsb.oshs.exe -q $LITMUSOPTS || echo "KIT: S+dsb.oshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.oshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.oshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.oshst+dmb.sy
"barrier test: S, P0 dsb.oshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB OSHST   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.oshst+dmb.sy.t
$KIT_WRAP ./S+dsb.oshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dsb.oshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.oshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.oshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.oshsts
"barrier test: S, P0 dsb.oshst, P1 dsb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB OSHST   ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB OSHST   | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.oshsts.t
$KIT_WRAP ./S+dsb.oshsts.exe -q $LITMUSOPTS || echo "KIT: S+dsb.oshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.st+dmb.sy
"barrier test: S, P0 dsb.st, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB ST      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.st+dmb.sy.t
$KIT_WRAP ./S+dsb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dsb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.sts
"barrier test: S, P0 dsb.st, P1 dsb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB ST      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB ST      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.sts.t
$KIT_WRAP ./S+dsb.sts.exe -q $LITMUSOPTS || echo "KIT: S+dsb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.sy+dmb.sy
"barrier test: S, P0 dsb.sy, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.sy+dmb.sy.t
$KIT_WRAP ./S+dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dsb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+dsb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dsb.sys
"barrier test: S, P0 dsb.sy, P1 dsb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DSB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 DSB SY      | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dsb.sys.t
$KIT_WRAP ./S+dsb.sys.exe -q $LITMUSOPTS || echo "KIT: S+dsb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+isb+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+isb+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+isb+dmb.sy
"barrier test: S, P0 isb, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | DMB SY      ;
 STR W0,[X1] | MOV W4,#1   ;
 ISB         | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+isb+dmb.sy.t
$KIT_WRAP ./S+isb+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+isb+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+isbs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+isbs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+isbs
"barrier test: S, P0 isb, P1 isb"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | ISB         ;
 STR W0,[X1] | MOV W4,#1   ;
 ISB         | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+isbs.t
$KIT_WRAP ./S+isbs.exe -q $LITMUSOPTS || echo "KIT: S+isbs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/S+pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+pos
"barrier test: S, P0 no barrier, P1 no barrier"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 MOV W4,#1   | MOV W4,#1   ;
 STR W0,[X1] | STR W4,[X2] ;
 STR W4,[X2] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+pos.t
$KIT_WRAP ./S+pos.exe -q $LITMUSOPTS || echo "KIT: S+pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ish+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.ish+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ish+dmb.sy
"barrier test: SB, P0 dmb.ish, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISH     | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ish+dmb.sy.t
$KIT_WRAP ./SB+dmb.ish+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ish+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ishld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.ishld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ishld+dmb.sy
"barrier test: SB, P0 dmb.ishld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISHLD   | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ishld+dmb.sy.t
$KIT_WRAP ./SB+dmb.ishld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ishld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ishlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.ishlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ishlds
"barrier test: SB, P0 dmb.ishld, P1 dmb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISHLD   | DMB ISHLD   ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ishlds.t
$KIT_WRAP ./SB+dmb.ishlds.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ishlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ishs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.ishs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ishs
"barrier test: SB, P0 dmb.ish, P1 dmb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISH     | DMB ISH     ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ishs.t
$KIT_WRAP ./SB+dmb.ishs.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ishs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ishst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.ishst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ishst+dmb.sy
"barrier test: SB, P0 dmb.ishst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISHST   | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ishst+dmb.sy.t
$KIT_WRAP ./SB+dmb.ishst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ishst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ishsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.ishsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ishsts
"barrier test: SB, P0 dmb.ishst, P1 dmb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ISHST   | DMB ISHST   ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ishsts.t
$KIT_WRAP ./SB+dmb.ishsts.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ishsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.ld+dmb.sy
"barrier test: SB, P0 dmb.ld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB LD      | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.ld+dmb.sy.t
$KIT_WRAP ./SB+dmb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.lds
"barrier test: SB, P0 dmb.ld, P1 dmb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB LD      | DMB LD      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.lds.t
$KIT_WRAP ./SB+dmb.lds.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.nsh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.nsh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.nsh+dmb.sy
"barrier test: SB, P0 dmb.nsh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSH     | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.nsh+dmb.sy.t
$KIT_WRAP ./SB+dmb.nsh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.nsh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.nshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.nshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.nshld+dmb.sy
"barrier test: SB, P0 dmb.nshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSHLD   | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.nshld+dmb.sy.t
$KIT_WRAP ./SB+dmb.nshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.nshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.nshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.nshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.nshlds
"barrier test: SB, P0 dmb.nshld, P1 dmb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSHLD   | DMB NSHLD   ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.nshlds.t
$KIT_WRAP ./SB+dmb.nshlds.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.nshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.nshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.nshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.nshs
"barrier test: SB, P0 dmb.nsh, P1 dmb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSH     | DMB NSH     ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.nshs.t
$KIT_WRAP ./SB+dmb.nshs.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.nshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.nshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.nshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.nshst+dmb.sy
"barrier test: SB, P0 dmb.nshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSHST   | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.nshst+dmb.sy.t
$KIT_WRAP ./SB+dmb.nshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.nshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.nshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.nshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.nshsts
"barrier test: SB, P0 dmb.nshst, P1 dmb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB NSHST   | DMB NSHST   ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.nshsts.t
$KIT_WRAP ./SB+dmb.nshsts.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.nshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.osh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.osh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.osh+dmb.sy
"barrier test: SB, P0 dmb.osh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSH     | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.osh+dmb.sy.t
$KIT_WRAP ./SB+dmb.osh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.osh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.oshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.oshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.oshld+dmb.sy
"barrier test: SB, P0 dmb.oshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSHLD   | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.oshld+dmb.sy.t
$KIT_WRAP ./SB+dmb.oshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.oshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.oshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.oshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.oshlds
"barrier test: SB, P0 dmb.oshld, P1 dmb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSHLD   | DMB OSHLD   ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.oshlds.t
$KIT_WRAP ./SB+dmb.oshlds.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.oshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.oshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.oshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.oshs
"barrier test: SB, P0 dmb.osh, P1 dmb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSH     | DMB OSH     ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.oshs.t
$KIT_WRAP ./SB+dmb.oshs.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.oshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.oshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.oshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.oshst+dmb.sy
"barrier test: SB, P0 dmb.oshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSHST   | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.oshst+dmb.sy.t
$KIT_WRAP ./SB+dmb.oshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.oshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.oshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.oshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.oshsts
"barrier test: SB, P0 dmb.oshst, P1 dmb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB OSHST   | DMB OSHST   ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.oshsts.t
$KIT_WRAP ./SB+dmb.oshsts.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.oshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.st+dmb.sy
"barrier test: SB, P0 dmb.st, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ST      | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.st+dmb.sy.t
$KIT_WRAP ./SB+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sts
"barrier test: SB, P0 dmb.st, P1 dmb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ST      | DMB ST      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.sts.t
$KIT_WRAP ./SB+dmb.sts.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sys
"barrier test: SB, P0 dmb.sy, P1 dmb.sy"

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

if [ ! -f SB+dsb.ish+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.ish+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.ish+dmb.sy
"barrier test: SB, P0 dsb.ish, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISH     | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.ish+dmb.sy.t
$KIT_WRAP ./SB+dsb.ish+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.ish+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.ishld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.ishld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.ishld+dmb.sy
"barrier test: SB, P0 dsb.ishld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISHLD   | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.ishld+dmb.sy.t
$KIT_WRAP ./SB+dsb.ishld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.ishld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.ishlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.ishlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.ishlds
"barrier test: SB, P0 dsb.ishld, P1 dsb.ishld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISHLD   | DSB ISHLD   ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.ishlds.t
$KIT_WRAP ./SB+dsb.ishlds.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.ishlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.ishs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.ishs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.ishs
"barrier test: SB, P0 dsb.ish, P1 dsb.ish"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISH     | DSB ISH     ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.ishs.t
$KIT_WRAP ./SB+dsb.ishs.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.ishs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.ishst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.ishst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.ishst+dmb.sy
"barrier test: SB, P0 dsb.ishst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISHST   | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.ishst+dmb.sy.t
$KIT_WRAP ./SB+dsb.ishst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.ishst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.ishsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.ishsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.ishsts
"barrier test: SB, P0 dsb.ishst, P1 dsb.ishst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ISHST   | DSB ISHST   ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.ishsts.t
$KIT_WRAP ./SB+dsb.ishsts.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.ishsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.ld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.ld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.ld+dmb.sy
"barrier test: SB, P0 dsb.ld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB LD      | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.ld+dmb.sy.t
$KIT_WRAP ./SB+dsb.ld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.ld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.lds
"barrier test: SB, P0 dsb.ld, P1 dsb.ld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB LD      | DSB LD      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.lds.t
$KIT_WRAP ./SB+dsb.lds.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.nsh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.nsh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.nsh+dmb.sy
"barrier test: SB, P0 dsb.nsh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSH     | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.nsh+dmb.sy.t
$KIT_WRAP ./SB+dsb.nsh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.nsh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.nshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.nshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.nshld+dmb.sy
"barrier test: SB, P0 dsb.nshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSHLD   | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.nshld+dmb.sy.t
$KIT_WRAP ./SB+dsb.nshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.nshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.nshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.nshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.nshlds
"barrier test: SB, P0 dsb.nshld, P1 dsb.nshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSHLD   | DSB NSHLD   ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.nshlds.t
$KIT_WRAP ./SB+dsb.nshlds.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.nshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.nshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.nshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.nshs
"barrier test: SB, P0 dsb.nsh, P1 dsb.nsh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSH     | DSB NSH     ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.nshs.t
$KIT_WRAP ./SB+dsb.nshs.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.nshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.nshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.nshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.nshst+dmb.sy
"barrier test: SB, P0 dsb.nshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSHST   | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.nshst+dmb.sy.t
$KIT_WRAP ./SB+dsb.nshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.nshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.nshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.nshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.nshsts
"barrier test: SB, P0 dsb.nshst, P1 dsb.nshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB NSHST   | DSB NSHST   ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.nshsts.t
$KIT_WRAP ./SB+dsb.nshsts.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.nshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.osh+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.osh+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.osh+dmb.sy
"barrier test: SB, P0 dsb.osh, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSH     | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.osh+dmb.sy.t
$KIT_WRAP ./SB+dsb.osh+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.osh+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.oshld+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.oshld+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.oshld+dmb.sy
"barrier test: SB, P0 dsb.oshld, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSHLD   | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.oshld+dmb.sy.t
$KIT_WRAP ./SB+dsb.oshld+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.oshld+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.oshlds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.oshlds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.oshlds
"barrier test: SB, P0 dsb.oshld, P1 dsb.oshld"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSHLD   | DSB OSHLD   ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.oshlds.t
$KIT_WRAP ./SB+dsb.oshlds.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.oshlds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.oshs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.oshs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.oshs
"barrier test: SB, P0 dsb.osh, P1 dsb.osh"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSH     | DSB OSH     ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.oshs.t
$KIT_WRAP ./SB+dsb.oshs.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.oshs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.oshst+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.oshst+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.oshst+dmb.sy
"barrier test: SB, P0 dsb.oshst, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSHST   | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.oshst+dmb.sy.t
$KIT_WRAP ./SB+dsb.oshst+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.oshst+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.oshsts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.oshsts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.oshsts
"barrier test: SB, P0 dsb.oshst, P1 dsb.oshst"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB OSHST   | DSB OSHST   ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.oshsts.t
$KIT_WRAP ./SB+dsb.oshsts.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.oshsts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.st+dmb.sy
"barrier test: SB, P0 dsb.st, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ST      | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.st+dmb.sy.t
$KIT_WRAP ./SB+dsb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.sts
"barrier test: SB, P0 dsb.st, P1 dsb.st"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB ST      | DSB ST      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.sts.t
$KIT_WRAP ./SB+dsb.sts.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.sy+dmb.sy
"barrier test: SB, P0 dsb.sy, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB SY      | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.sy+dmb.sy.t
$KIT_WRAP ./SB+dsb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+dsb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.sys
"barrier test: SB, P0 dsb.sy, P1 dsb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DSB SY      | DSB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.sys.t
$KIT_WRAP ./SB+dsb.sys.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+isb+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+isb+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+isb+dmb.sy
"barrier test: SB, P0 isb, P1 dmb.sy"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 ISB         | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+isb+dmb.sy.t
$KIT_WRAP ./SB+isb+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+isb+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+isbs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+isbs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+isbs
"barrier test: SB, P0 isb, P1 isb"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 ISB         | ISB         ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+isbs.t
$KIT_WRAP ./SB+isbs.exe -q $LITMUSOPTS || echo "KIT: SB+isbs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-a64/SB+pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+pos
"barrier test: SB, P0 no barrier, P1 no barrier"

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
cat SB+pos.t
$KIT_WRAP ./SB+pos.exe -q $LITMUSOPTS || echo "KIT: SB+pos.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-pairs.cfg -o ../stress/arm64-pairs/src/barrier-a64 barrier-a64/2+2W+dmb.ish+dmb.sy.litmus barrier-a64/2+2W+dmb.ishld+dmb.sy.litmus barrier-a64/2+2W+dmb.ishlds.litmus barrier-a64/2+2W+dmb.ishs.litmus barrier-a64/2+2W+dmb.ishst+dmb.sy.litmus barrier-a64/2+2W+dmb.ishsts.litmus barrier-a64/2+2W+dmb.ld+dmb.sy.litmus barrier-a64/2+2W+dmb.lds.litmus barrier-a64/2+2W+dmb.nsh+dmb.sy.litmus barrier-a64/2+2W+dmb.nshld+dmb.sy.litmus barrier-a64/2+2W+dmb.nshlds.litmus barrier-a64/2+2W+dmb.nshs.litmus barrier-a64/2+2W+dmb.nshst+dmb.sy.litmus barrier-a64/2+2W+dmb.nshsts.litmus barrier-a64/2+2W+dmb.osh+dmb.sy.litmus barrier-a64/2+2W+dmb.oshld+dmb.sy.litmus barrier-a64/2+2W+dmb.oshlds.litmus barrier-a64/2+2W+dmb.oshs.litmus barrier-a64/2+2W+dmb.oshst+dmb.sy.litmus barrier-a64/2+2W+dmb.oshsts.litmus barrier-a64/2+2W+dmb.st+dmb.sy.litmus barrier-a64/2+2W+dmb.sts.litmus barrier-a64/2+2W+dmb.sys.litmus barrier-a64/2+2W+dsb.ish+dmb.sy.litmus barrier-a64/2+2W+dsb.ishld+dmb.sy.litmus barrier-a64/2+2W+dsb.ishlds.litmus barrier-a64/2+2W+dsb.ishs.litmus barrier-a64/2+2W+dsb.ishst+dmb.sy.litmus barrier-a64/2+2W+dsb.ishsts.litmus barrier-a64/2+2W+dsb.ld+dmb.sy.litmus barrier-a64/2+2W+dsb.lds.litmus barrier-a64/2+2W+dsb.nsh+dmb.sy.litmus barrier-a64/2+2W+dsb.nshld+dmb.sy.litmus barrier-a64/2+2W+dsb.nshlds.litmus barrier-a64/2+2W+dsb.nshs.litmus barrier-a64/2+2W+dsb.nshst+dmb.sy.litmus barrier-a64/2+2W+dsb.nshsts.litmus barrier-a64/2+2W+dsb.osh+dmb.sy.litmus barrier-a64/2+2W+dsb.oshld+dmb.sy.litmus barrier-a64/2+2W+dsb.oshlds.litmus barrier-a64/2+2W+dsb.oshs.litmus barrier-a64/2+2W+dsb.oshst+dmb.sy.litmus barrier-a64/2+2W+dsb.oshsts.litmus barrier-a64/2+2W+dsb.st+dmb.sy.litmus barrier-a64/2+2W+dsb.sts.litmus barrier-a64/2+2W+dsb.sy+dmb.sy.litmus barrier-a64/2+2W+dsb.sys.litmus barrier-a64/2+2W+isb+dmb.sy.litmus barrier-a64/2+2W+isbs.litmus barrier-a64/2+2W+pos.litmus barrier-a64/MP+dmb.ish+dmb.sy.litmus barrier-a64/MP+dmb.ishld+dmb.sy.litmus barrier-a64/MP+dmb.ishlds.litmus barrier-a64/MP+dmb.ishs.litmus barrier-a64/MP+dmb.ishst+dmb.sy.litmus barrier-a64/MP+dmb.ishsts.litmus barrier-a64/MP+dmb.ld+dmb.sy.litmus barrier-a64/MP+dmb.lds.litmus barrier-a64/MP+dmb.nsh+dmb.sy.litmus barrier-a64/MP+dmb.nshld+dmb.sy.litmus barrier-a64/MP+dmb.nshlds.litmus barrier-a64/MP+dmb.nshs.litmus barrier-a64/MP+dmb.nshst+dmb.sy.litmus barrier-a64/MP+dmb.nshsts.litmus barrier-a64/MP+dmb.osh+dmb.sy.litmus barrier-a64/MP+dmb.oshld+dmb.sy.litmus barrier-a64/MP+dmb.oshlds.litmus barrier-a64/MP+dmb.oshs.litmus barrier-a64/MP+dmb.oshst+dmb.sy.litmus barrier-a64/MP+dmb.oshsts.litmus barrier-a64/MP+dmb.st+dmb.sy.litmus barrier-a64/MP+dmb.sts.litmus barrier-a64/MP+dmb.sy+dmb.ish.litmus barrier-a64/MP+dmb.sy+dmb.ishld.litmus barrier-a64/MP+dmb.sy+dmb.ishst.litmus barrier-a64/MP+dmb.sy+dmb.ld.litmus barrier-a64/MP+dmb.sy+dmb.nsh.litmus barrier-a64/MP+dmb.sy+dmb.nshld.litmus barrier-a64/MP+dmb.sy+dmb.nshst.litmus barrier-a64/MP+dmb.sy+dmb.osh.litmus barrier-a64/MP+dmb.sy+dmb.oshld.litmus barrier-a64/MP+dmb.sy+dmb.oshst.litmus barrier-a64/MP+dmb.sy+dmb.st.litmus barrier-a64/MP+dmb.sy+dsb.ish.litmus barrier-a64/MP+dmb.sy+dsb.ishld.litmus barrier-a64/MP+dmb.sy+dsb.ishst.litmus barrier-a64/MP+dmb.sy+dsb.ld.litmus barrier-a64/MP+dmb.sy+dsb.nsh.litmus barrier-a64/MP+dmb.sy+dsb.nshld.litmus barrier-a64/MP+dmb.sy+dsb.nshst.litmus barrier-a64/MP+dmb.sy+dsb.osh.litmus barrier-a64/MP+dmb.sy+dsb.oshld.litmus barrier-a64/MP+dmb.sy+dsb.oshst.litmus barrier-a64/MP+dmb.sy+dsb.st.litmus barrier-a64/MP+dmb.sy+dsb.sy.litmus barrier-a64/MP+dmb.sy+isb.litmus barrier-a64/MP+dmb.sys.litmus barrier-a64/MP+dsb.ish+dmb.sy.litmus barrier-a64/MP+dsb.ishld+dmb.sy.litmus barrier-a64/MP+dsb.ishlds.litmus barrier-a64/MP+dsb.ishs.litmus barrier-a64/MP+dsb.ishst+dmb.sy.litmus barrier-a64/MP+dsb.ishsts.litmus barrier-a64/MP+dsb.ld+dmb.sy.litmus barrier-a64/MP+dsb.lds.litmus barrier-a64/MP+dsb.nsh+dmb.sy.litmus barrier-a64/MP+dsb.nshld+dmb.sy.litmus barrier-a64/MP+dsb.nshlds.litmus barrier-a64/MP+dsb.nshs.litmus barrier-a64/MP+dsb.nshst+dmb.sy.litmus barrier-a64/MP+dsb.nshsts.litmus barrier-a64/MP+dsb.osh+dmb.sy.litmus barrier-a64/MP+dsb.oshld+dmb.sy.litmus barrier-a64/MP+dsb.oshlds.litmus barrier-a64/MP+dsb.oshs.litmus barrier-a64/MP+dsb.oshst+dmb.sy.litmus barrier-a64/MP+dsb.oshsts.litmus barrier-a64/MP+dsb.st+dmb.sy.litmus barrier-a64/MP+dsb.sts.litmus barrier-a64/MP+dsb.sy+dmb.sy.litmus barrier-a64/MP+dsb.sys.litmus barrier-a64/MP+isb+dmb.sy.litmus barrier-a64/MP+isbs.litmus barrier-a64/MP+pos.litmus barrier-a64/R+dmb.ish+dmb.sy.litmus barrier-a64/R+dmb.ishld+dmb.sy.litmus barrier-a64/R+dmb.ishlds.litmus barrier-a64/R+dmb.ishs.litmus barrier-a64/R+dmb.ishst+dmb.sy.litmus barrier-a64/R+dmb.ishsts.litmus barrier-a64/R+dmb.ld+dmb.sy.litmus barrier-a64/R+dmb.lds.litmus barrier-a64/R+dmb.nsh+dmb.sy.litmus barrier-a64/R+dmb.nshld+dmb.sy.litmus barrier-a64/R+dmb.nshlds.litmus barrier-a64/R+dmb.nshs.litmus barrier-a64/R+dmb.nshst+dmb.sy.litmus barrier-a64/R+dmb.nshsts.litmus barrier-a64/R+dmb.osh+dmb.sy.litmus barrier-a64/R+dmb.oshld+dmb.sy.litmus barrier-a64/R+dmb.oshlds.litmus barrier-a64/R+dmb.oshs.litmus barrier-a64/R+dmb.oshst+dmb.sy.litmus barrier-a64/R+dmb.oshsts.litmus barrier-a64/R+dmb.st+dmb.sy.litmus barrier-a64/R+dmb.sts.litmus barrier-a64/R+dmb.sy+dmb.ish.litmus barrier-a64/R+dmb.sy+dmb.ishld.litmus barrier-a64/R+dmb.sy+dmb.ishst.litmus barrier-a64/R+dmb.sy+dmb.ld.litmus barrier-a64/R+dmb.sy+dmb.nsh.litmus barrier-a64/R+dmb.sy+dmb.nshld.litmus barrier-a64/R+dmb.sy+dmb.nshst.litmus barrier-a64/R+dmb.sy+dmb.osh.litmus barrier-a64/R+dmb.sy+dmb.oshld.litmus barrier-a64/R+dmb.sy+dmb.oshst.litmus barrier-a64/R+dmb.sy+dmb.st.litmus barrier-a64/R+dmb.sy+dsb.ish.litmus barrier-a64/R+dmb.sy+dsb.ishld.litmus barrier-a64/R+dmb.sy+dsb.ishst.litmus barrier-a64/R+dmb.sy+dsb.ld.litmus barrier-a64/R+dmb.sy+dsb.nsh.litmus barrier-a64/R+dmb.sy+dsb.nshld.litmus barrier-a64/R+dmb.sy+dsb.nshst.litmus barrier-a64/R+dmb.sy+dsb.osh.litmus barrier-a64/R+dmb.sy+dsb.oshld.litmus barrier-a64/R+dmb.sy+dsb.oshst.litmus barrier-a64/R+dmb.sy+dsb.st.litmus barrier-a64/R+dmb.sy+dsb.sy.litmus barrier-a64/R+dmb.sy+isb.litmus barrier-a64/R+dmb.sys.litmus barrier-a64/R+dsb.ish+dmb.sy.litmus barrier-a64/R+dsb.ishld+dmb.sy.litmus barrier-a64/R+dsb.ishlds.litmus barrier-a64/R+dsb.ishs.litmus barrier-a64/R+dsb.ishst+dmb.sy.litmus barrier-a64/R+dsb.ishsts.litmus barrier-a64/R+dsb.ld+dmb.sy.litmus barrier-a64/R+dsb.lds.litmus barrier-a64/R+dsb.nsh+dmb.sy.litmus barrier-a64/R+dsb.nshld+dmb.sy.litmus barrier-a64/R+dsb.nshlds.litmus barrier-a64/R+dsb.nshs.litmus barrier-a64/R+dsb.nshst+dmb.sy.litmus barrier-a64/R+dsb.nshsts.litmus barrier-a64/R+dsb.osh+dmb.sy.litmus barrier-a64/R+dsb.oshld+dmb.sy.litmus barrier-a64/R+dsb.oshlds.litmus barrier-a64/R+dsb.oshs.litmus barrier-a64/R+dsb.oshst+dmb.sy.litmus barrier-a64/R+dsb.oshsts.litmus barrier-a64/R+dsb.st+dmb.sy.litmus barrier-a64/R+dsb.sts.litmus barrier-a64/R+dsb.sy+dmb.sy.litmus barrier-a64/R+dsb.sys.litmus barrier-a64/R+isb+dmb.sy.litmus barrier-a64/R+isbs.litmus barrier-a64/R+pos.litmus barrier-a64/S+dmb.ish+dmb.sy.litmus barrier-a64/S+dmb.ishld+dmb.sy.litmus barrier-a64/S+dmb.ishlds.litmus barrier-a64/S+dmb.ishs.litmus barrier-a64/S+dmb.ishst+dmb.sy.litmus barrier-a64/S+dmb.ishsts.litmus barrier-a64/S+dmb.ld+dmb.sy.litmus barrier-a64/S+dmb.lds.litmus barrier-a64/S+dmb.nsh+dmb.sy.litmus barrier-a64/S+dmb.nshld+dmb.sy.litmus barrier-a64/S+dmb.nshlds.litmus barrier-a64/S+dmb.nshs.litmus barrier-a64/S+dmb.nshst+dmb.sy.litmus barrier-a64/S+dmb.nshsts.litmus barrier-a64/S+dmb.osh+dmb.sy.litmus barrier-a64/S+dmb.oshld+dmb.sy.litmus barrier-a64/S+dmb.oshlds.litmus barrier-a64/S+dmb.oshs.litmus barrier-a64/S+dmb.oshst+dmb.sy.litmus barrier-a64/S+dmb.oshsts.litmus barrier-a64/S+dmb.st+dmb.sy.litmus barrier-a64/S+dmb.sts.litmus barrier-a64/S+dmb.sy+dmb.ish.litmus barrier-a64/S+dmb.sy+dmb.ishld.litmus barrier-a64/S+dmb.sy+dmb.ishst.litmus barrier-a64/S+dmb.sy+dmb.ld.litmus barrier-a64/S+dmb.sy+dmb.nsh.litmus barrier-a64/S+dmb.sy+dmb.nshld.litmus barrier-a64/S+dmb.sy+dmb.nshst.litmus barrier-a64/S+dmb.sy+dmb.osh.litmus barrier-a64/S+dmb.sy+dmb.oshld.litmus barrier-a64/S+dmb.sy+dmb.oshst.litmus barrier-a64/S+dmb.sy+dmb.st.litmus barrier-a64/S+dmb.sy+dsb.ish.litmus barrier-a64/S+dmb.sy+dsb.ishld.litmus barrier-a64/S+dmb.sy+dsb.ishst.litmus barrier-a64/S+dmb.sy+dsb.ld.litmus barrier-a64/S+dmb.sy+dsb.nsh.litmus barrier-a64/S+dmb.sy+dsb.nshld.litmus barrier-a64/S+dmb.sy+dsb.nshst.litmus barrier-a64/S+dmb.sy+dsb.osh.litmus barrier-a64/S+dmb.sy+dsb.oshld.litmus barrier-a64/S+dmb.sy+dsb.oshst.litmus barrier-a64/S+dmb.sy+dsb.st.litmus barrier-a64/S+dmb.sy+dsb.sy.litmus barrier-a64/S+dmb.sy+isb.litmus barrier-a64/S+dmb.sys.litmus barrier-a64/S+dsb.ish+dmb.sy.litmus barrier-a64/S+dsb.ishld+dmb.sy.litmus barrier-a64/S+dsb.ishlds.litmus barrier-a64/S+dsb.ishs.litmus barrier-a64/S+dsb.ishst+dmb.sy.litmus barrier-a64/S+dsb.ishsts.litmus barrier-a64/S+dsb.ld+dmb.sy.litmus barrier-a64/S+dsb.lds.litmus barrier-a64/S+dsb.nsh+dmb.sy.litmus barrier-a64/S+dsb.nshld+dmb.sy.litmus barrier-a64/S+dsb.nshlds.litmus barrier-a64/S+dsb.nshs.litmus barrier-a64/S+dsb.nshst+dmb.sy.litmus barrier-a64/S+dsb.nshsts.litmus barrier-a64/S+dsb.osh+dmb.sy.litmus barrier-a64/S+dsb.oshld+dmb.sy.litmus barrier-a64/S+dsb.oshlds.litmus barrier-a64/S+dsb.oshs.litmus barrier-a64/S+dsb.oshst+dmb.sy.litmus barrier-a64/S+dsb.oshsts.litmus barrier-a64/S+dsb.st+dmb.sy.litmus barrier-a64/S+dsb.sts.litmus barrier-a64/S+dsb.sy+dmb.sy.litmus barrier-a64/S+dsb.sys.litmus barrier-a64/S+isb+dmb.sy.litmus barrier-a64/S+isbs.litmus barrier-a64/S+pos.litmus barrier-a64/SB+dmb.ish+dmb.sy.litmus barrier-a64/SB+dmb.ishld+dmb.sy.litmus barrier-a64/SB+dmb.ishlds.litmus barrier-a64/SB+dmb.ishs.litmus barrier-a64/SB+dmb.ishst+dmb.sy.litmus barrier-a64/SB+dmb.ishsts.litmus barrier-a64/SB+dmb.ld+dmb.sy.litmus barrier-a64/SB+dmb.lds.litmus barrier-a64/SB+dmb.nsh+dmb.sy.litmus barrier-a64/SB+dmb.nshld+dmb.sy.litmus barrier-a64/SB+dmb.nshlds.litmus barrier-a64/SB+dmb.nshs.litmus barrier-a64/SB+dmb.nshst+dmb.sy.litmus barrier-a64/SB+dmb.nshsts.litmus barrier-a64/SB+dmb.osh+dmb.sy.litmus barrier-a64/SB+dmb.oshld+dmb.sy.litmus barrier-a64/SB+dmb.oshlds.litmus barrier-a64/SB+dmb.oshs.litmus barrier-a64/SB+dmb.oshst+dmb.sy.litmus barrier-a64/SB+dmb.oshsts.litmus barrier-a64/SB+dmb.st+dmb.sy.litmus barrier-a64/SB+dmb.sts.litmus barrier-a64/SB+dmb.sys.litmus barrier-a64/SB+dsb.ish+dmb.sy.litmus barrier-a64/SB+dsb.ishld+dmb.sy.litmus barrier-a64/SB+dsb.ishlds.litmus barrier-a64/SB+dsb.ishs.litmus barrier-a64/SB+dsb.ishst+dmb.sy.litmus barrier-a64/SB+dsb.ishsts.litmus barrier-a64/SB+dsb.ld+dmb.sy.litmus barrier-a64/SB+dsb.lds.litmus barrier-a64/SB+dsb.nsh+dmb.sy.litmus barrier-a64/SB+dsb.nshld+dmb.sy.litmus barrier-a64/SB+dsb.nshlds.litmus barrier-a64/SB+dsb.nshs.litmus barrier-a64/SB+dsb.nshst+dmb.sy.litmus barrier-a64/SB+dsb.nshsts.litmus barrier-a64/SB+dsb.osh+dmb.sy.litmus barrier-a64/SB+dsb.oshld+dmb.sy.litmus barrier-a64/SB+dsb.oshlds.litmus barrier-a64/SB+dsb.oshs.litmus barrier-a64/SB+dsb.oshst+dmb.sy.litmus barrier-a64/SB+dsb.oshsts.litmus barrier-a64/SB+dsb.st+dmb.sy.litmus barrier-a64/SB+dsb.sts.litmus barrier-a64/SB+dsb.sy+dmb.sy.litmus barrier-a64/SB+dsb.sys.litmus barrier-a64/SB+isb+dmb.sy.litmus barrier-a64/SB+isbs.litmus barrier-a64/SB+pos.litmus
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
