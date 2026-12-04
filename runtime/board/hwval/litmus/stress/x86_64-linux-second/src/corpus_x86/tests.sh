#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/2+2W+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 2+2W+mfence+po
"MFencedWW Wse PodWW Wse"

{
}
 P0         | P1         ;
 MOV [x],$2 | MOV [y],$2 ;
 MFENCE     | MOV [x],$1 ;
 MOV [y],$1 |            ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+mfence+po.t
$KIT_WRAP ./2+2W+mfence+po.exe -q $LITMUSOPTS || echo "KIT: 2+2W+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/2+2W+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 2+2W+mfences
"MFencedWW Wse MFencedWW Wse"

{
}
 P0         | P1         ;
 MOV [x],$2 | MOV [y],$2 ;
 MFENCE     | MFENCE     ;
 MOV [y],$1 | MOV [x],$1 ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+mfences.t
$KIT_WRAP ./2+2W+mfences.exe -q $LITMUSOPTS || echo "KIT: 2+2W+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/2+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 2+2W
"PodWW Wse PodWW Wse"

{
}
 P0         | P1         ;
 MOV [x],$2 | MOV [y],$2 ;
 MOV [y],$1 | MOV [x],$1 ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W.t
$KIT_WRAP ./2+2W.exe -q $LITMUSOPTS || echo "KIT: 2+2W.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/LB+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 LB+mfence+po
"MFencedRW Rfe PodRW Rfe"

{
}
 P0          | P1          ;
 MOV EAX,[x] | MOV EAX,[y] ;
 MFENCE      | MOV [x],$1  ;
 MOV [y],$1  |             ;

exists (0:EAX=1 /\ 1:EAX=1)
Generated assembler
EOF
cat LB+mfence+po.t
$KIT_WRAP ./LB+mfence+po.exe -q $LITMUSOPTS || echo "KIT: LB+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/LB+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 LB+mfences
"MFencedRW Rfe MFencedRW Rfe"

{
}
 P0          | P1          ;
 MOV EAX,[x] | MOV EAX,[y] ;
 MFENCE      | MFENCE      ;
 MOV [y],$1  | MOV [x],$1  ;

exists (0:EAX=1 /\ 1:EAX=1)
Generated assembler
EOF
cat LB+mfences.t
$KIT_WRAP ./LB+mfences.exe -q $LITMUSOPTS || echo "KIT: LB+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/LB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 LB
"PodRW Rfe PodRW Rfe"

{
}
 P0          | P1          ;
 MOV EAX,[x] | MOV EAX,[y] ;
 MOV [y],$1  | MOV [x],$1  ;

exists (0:EAX=1 /\ 1:EAX=1)
Generated assembler
EOF
cat LB.t
$KIT_WRAP ./LB.exe -q $LITMUSOPTS || echo "KIT: LB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/MP+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 MP+mfence+po
"MFencedWW Rfe PodRR Fre"

{
}
 P0         | P1          ;
 MOV [x],$1 | MOV EAX,[y] ;
 MFENCE     | MOV EBX,[x] ;
 MOV [y],$1 |             ;

exists (1:EAX=1 /\ 1:EBX=0)
Generated assembler
EOF
cat MP+mfence+po.t
$KIT_WRAP ./MP+mfence+po.exe -q $LITMUSOPTS || echo "KIT: MP+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/MP+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 MP+mfences
"MFencedWW Rfe MFencedRR Fre"

{
}
 P0         | P1          ;
 MOV [x],$1 | MOV EAX,[y] ;
 MFENCE     | MFENCE      ;
 MOV [y],$1 | MOV EBX,[x] ;

exists (1:EAX=1 /\ 1:EBX=0)
Generated assembler
EOF
cat MP+mfences.t
$KIT_WRAP ./MP+mfences.exe -q $LITMUSOPTS || echo "KIT: MP+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/MP+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 MP+po+mfence
"PodWW Rfe MFencedRR Fre"

{
}
 P0         | P1          ;
 MOV [x],$1 | MOV EAX,[y] ;
 MOV [y],$1 | MFENCE      ;
            | MOV EBX,[x] ;

exists (1:EAX=1 /\ 1:EBX=0)
Generated assembler
EOF
cat MP+po+mfence.t
$KIT_WRAP ./MP+po+mfence.exe -q $LITMUSOPTS || echo "KIT: MP+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 MP
"PodWW Rfe PodRR Fre"

{
}
 P0         | P1          ;
 MOV [x],$1 | MOV EAX,[y] ;
 MOV [y],$1 | MOV EBX,[x] ;

exists (1:EAX=1 /\ 1:EBX=0)
Generated assembler
EOF
cat MP.t
$KIT_WRAP ./MP.exe -q $LITMUSOPTS || echo "KIT: MP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/R+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 R+mfence+po
"MFencedWW Wse PodWR Fre"

{
}
 P0         | P1          ;
 MOV [x],$1 | MOV [y],$2  ;
 MFENCE     | MOV EAX,[x] ;
 MOV [y],$1 |             ;

exists ([y]=2 /\ 1:EAX=0)
Generated assembler
EOF
cat R+mfence+po.t
$KIT_WRAP ./R+mfence+po.exe -q $LITMUSOPTS || echo "KIT: R+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/R+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 R+mfences
"MFencedWW Wse MFencedWR Fre"

{
}
 P0         | P1          ;
 MOV [x],$1 | MOV [y],$2  ;
 MFENCE     | MFENCE      ;
 MOV [y],$1 | MOV EAX,[x] ;

exists ([y]=2 /\ 1:EAX=0)
Generated assembler
EOF
cat R+mfences.t
$KIT_WRAP ./R+mfences.exe -q $LITMUSOPTS || echo "KIT: R+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/R+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 R+po+mfence
"PodWW Wse MFencedWR Fre"

{
}
 P0         | P1          ;
 MOV [x],$1 | MOV [y],$2  ;
 MOV [y],$1 | MFENCE      ;
            | MOV EAX,[x] ;

exists ([y]=2 /\ 1:EAX=0)
Generated assembler
EOF
cat R+po+mfence.t
$KIT_WRAP ./R+po+mfence.exe -q $LITMUSOPTS || echo "KIT: R+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/R.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 R
"PodWW Wse PodWR Fre"

{
}
 P0         | P1          ;
 MOV [x],$1 | MOV [y],$2  ;
 MOV [y],$1 | MOV EAX,[x] ;

exists ([y]=2 /\ 1:EAX=0)
Generated assembler
EOF
cat R.t
$KIT_WRAP ./R.exe -q $LITMUSOPTS || echo "KIT: R.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/S+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 S+mfence+po
"MFencedWW Rfe PodRW Wse"

{
}
 P0         | P1          ;
 MOV [x],$2 | MOV EAX,[y] ;
 MFENCE     | MOV [x],$1  ;
 MOV [y],$1 |             ;

exists ([x]=2 /\ 1:EAX=1)
Generated assembler
EOF
cat S+mfence+po.t
$KIT_WRAP ./S+mfence+po.exe -q $LITMUSOPTS || echo "KIT: S+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/S+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 S+mfences
"MFencedWW Rfe MFencedRW Wse"

{
}
 P0         | P1          ;
 MOV [x],$2 | MOV EAX,[y] ;
 MFENCE     | MFENCE      ;
 MOV [y],$1 | MOV [x],$1  ;

exists ([x]=2 /\ 1:EAX=1)
Generated assembler
EOF
cat S+mfences.t
$KIT_WRAP ./S+mfences.exe -q $LITMUSOPTS || echo "KIT: S+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/S+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 S+po+mfence
"PodWW Rfe MFencedRW Wse"

{
}
 P0         | P1          ;
 MOV [x],$2 | MOV EAX,[y] ;
 MOV [y],$1 | MFENCE      ;
            | MOV [x],$1  ;

exists ([x]=2 /\ 1:EAX=1)
Generated assembler
EOF
cat S+po+mfence.t
$KIT_WRAP ./S+po+mfence.exe -q $LITMUSOPTS || echo "KIT: S+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/S.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 S
"PodWW Rfe PodRW Wse"

{
}
 P0         | P1          ;
 MOV [x],$2 | MOV EAX,[y] ;
 MOV [y],$1 | MOV [x],$1  ;

exists ([x]=2 /\ 1:EAX=1)
Generated assembler
EOF
cat S.t
$KIT_WRAP ./S.exe -q $LITMUSOPTS || echo "KIT: S.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/SB+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 SB+mfence+po
"MFencedWR Fre PodWR Fre"

{
}
 P0          | P1          ;
 MOV [x],$1  | MOV [y],$1  ;
 MFENCE      | MOV EAX,[x] ;
 MOV EAX,[y] |             ;

exists (0:EAX=0 /\ 1:EAX=0)
Generated assembler
EOF
cat SB+mfence+po.t
$KIT_WRAP ./SB+mfence+po.exe -q $LITMUSOPTS || echo "KIT: SB+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/SB+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 SB+mfences
"MFencedWR Fre MFencedWR Fre"

{
}
 P0          | P1          ;
 MOV [x],$1  | MOV [y],$1  ;
 MFENCE      | MFENCE      ;
 MOV EAX,[y] | MOV EAX,[x] ;

exists (0:EAX=0 /\ 1:EAX=0)
Generated assembler
EOF
cat SB+mfences.t
$KIT_WRAP ./SB+mfences.exe -q $LITMUSOPTS || echo "KIT: SB+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86/SB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86 SB
"PodWR Fre PodWR Fre"

{
}
 P0          | P1          ;
 MOV [x],$1  | MOV [y],$1  ;
 MOV EAX,[y] | MOV EAX,[x] ;

exists (0:EAX=0 /\ 1:EAX=0)
Generated assembler
EOF
cat SB.t
$KIT_WRAP ./SB.exe -q $LITMUSOPTS || echo "KIT: SB.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/x86_64-linux-second.cfg -o ../stress/x86_64-linux-second/src/corpus_x86 corpus/x86/2+2W+mfence+po.litmus corpus/x86/2+2W+mfences.litmus corpus/x86/2+2W.litmus corpus/x86/LB+mfence+po.litmus corpus/x86/LB+mfences.litmus corpus/x86/LB.litmus corpus/x86/MP+mfence+po.litmus corpus/x86/MP+mfences.litmus corpus/x86/MP+po+mfence.litmus corpus/x86/MP.litmus corpus/x86/R+mfence+po.litmus corpus/x86/R+mfences.litmus corpus/x86/R+po+mfence.litmus corpus/x86/R.litmus corpus/x86/S+mfence+po.litmus corpus/x86/S+mfences.litmus corpus/x86/S+po+mfence.litmus corpus/x86/S.litmus corpus/x86/SB+mfence+po.litmus corpus/x86/SB+mfences.litmus corpus/x86/SB.litmus
Parameters
#define SIZE_OF_TEST 5000
#define NUMBER_OF_RUN 200
#define AVAIL 0
#define STRIDE 1
#define MAX_LOOP 0
/* gcc options: -D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread */
/* barrier: timebase (2048) */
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
