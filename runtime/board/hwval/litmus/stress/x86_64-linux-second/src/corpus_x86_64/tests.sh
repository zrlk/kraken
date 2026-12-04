#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/2+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W
"PodWW Coe PodWW Coe"

{
}
 P0          | P1          ;
 movl $2,(x) | movl $2,(y) ;
 movl $1,(y) | movl $1,(x) ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W.t
$KIT_WRAP ./2+2W.exe -q $LITMUSOPTS || echo "KIT: 2+2W.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/LB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB
"PodRW Rfe PodRW Rfe"

{
}
 P0            | P1            ;
 movl (x),%eax | movl (y),%eax ;
 movl $1,(y)   | movl $1,(x)   ;

exists (0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat LB.t
$KIT_WRAP ./LB.exe -q $LITMUSOPTS || echo "KIT: LB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+po-rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/MP+po+po-rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+po+po-rfi-po
"PodWW Rfe PodRW Rfi PodRR Fre"

{
}
 P0          | P1            ;
 movl $1,(x) | movl (y),%eax ;
 movl $1,(y) | movl $1,(z)   ;
             | movl (z),%ebx ;
             | movl (x),%ecx ;

exists (1:rax=1 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+po+po-rfi-po.t
$KIT_WRAP ./MP+po+po-rfi-po.exe -q $LITMUSOPTS || echo "KIT: MP+po+po-rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP
"PodWW Rfe PodRR Fre"

{
}
 P0          | P1            ;
 movl $1,(x) | movl (y),%eax ;
 movl $1,(y) | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat MP.t
$KIT_WRAP ./MP.exe -q $LITMUSOPTS || echo "KIT: MP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/R+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+po+mfence
"PodWW Coe MFencedWR Fre"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 movl $1,(y) | mfence        ;
             | movl (x),%eax ;

exists ([y]=2 /\ 1:rax=0)
Generated assembler
EOF
cat R+po+mfence.t
$KIT_WRAP ./R+po+mfence.exe -q $LITMUSOPTS || echo "KIT: R+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+po-rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/R+po+po-rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+po+po-rfi-po
"PodWW Coe PodWW Rfi PodRR Fre"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 movl $1,(y) | movl $1,(z)   ;
             | movl (z),%eax ;
             | movl (x),%ebx ;

exists ([y]=2 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat R+po+po-rfi-po.t
$KIT_WRAP ./R+po+po-rfi-po.exe -q $LITMUSOPTS || echo "KIT: R+po+po-rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/R+po+rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+po+rfi-po
"PodWW Coe Rfi PodRR Fre"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 movl $1,(y) | movl (y),%eax ;
             | movl (x),%ebx ;

exists ([y]=2 /\ 1:rax=2 /\ 1:rbx=0)
Generated assembler
EOF
cat R+po+rfi-po.t
$KIT_WRAP ./R+po+rfi-po.exe -q $LITMUSOPTS || echo "KIT: R+po+rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/R.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R
"PodWW Coe PodWR Fre"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 movl $1,(y) | movl (x),%eax ;

exists ([y]=2 /\ 1:rax=0)
Generated assembler
EOF
cat R.t
$KIT_WRAP ./R.exe -q $LITMUSOPTS || echo "KIT: R.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/RWC+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 RWC+po+mfence
"Rfe PodRR Fre MFencedWR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (x),%eax | movl $1,(y)   ;
             | movl (y),%ebx | mfence        ;
             |               | movl (x),%eax ;

exists (1:rax=1 /\ 1:rbx=0 /\ 2:rax=0)
Generated assembler
EOF
cat RWC+po+mfence.t
$KIT_WRAP ./RWC+po+mfence.exe -q $LITMUSOPTS || echo "KIT: RWC+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+po+rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/RWC+po+rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 RWC+po+rfi-po
"Rfe PodRR Fre Rfi PodRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (x),%eax | movl $1,(y)   ;
             | movl (y),%ebx | movl (y),%eax ;
             |               | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat RWC+po+rfi-po.t
$KIT_WRAP ./RWC+po+rfi-po.exe -q $LITMUSOPTS || echo "KIT: RWC+po+rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/RWC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 RWC
"Rfe PodRR Fre PodWR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (x),%eax | movl $1,(y)   ;
             | movl (y),%ebx | movl (x),%eax ;

exists (1:rax=1 /\ 1:rbx=0 /\ 2:rax=0)
Generated assembler
EOF
cat RWC.t
$KIT_WRAP ./RWC.exe -q $LITMUSOPTS || echo "KIT: RWC.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/S.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S
"PodWW Rfe PodRW Coe"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (y),%eax ;
 movl $1,(y) | movl $1,(x)   ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S.t
$KIT_WRAP ./S.exe -q $LITMUSOPTS || echo "KIT: S.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+mfence+po-rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/SB+mfence+po-rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+mfence+po-rfi-po
"MFencedWR Fre PodWW Rfi PodRR Fre"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 mfence        | movl $1,(z)   ;
 movl (y),%eax | movl (z),%eax ;
               | movl (x),%ebx ;

exists (0:rax=0 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat SB+mfence+po-rfi-po.t
$KIT_WRAP ./SB+mfence+po-rfi-po.exe -q $LITMUSOPTS || echo "KIT: SB+mfence+po-rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/SB+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+mfence+po
"MFencedWR Fre PodWR Fre"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 mfence        | movl (x),%eax ;
 movl (y),%eax |               ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat SB+mfence+po.t
$KIT_WRAP ./SB+mfence+po.exe -q $LITMUSOPTS || echo "KIT: SB+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+mfence+rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/SB+mfence+rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+mfence+rfi-po
"MFencedWR Fre Rfi PodRR Fre"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 mfence        | movl (y),%eax ;
 movl (y),%eax | movl (x),%ebx ;

exists (0:rax=0 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat SB+mfence+rfi-po.t
$KIT_WRAP ./SB+mfence+rfi-po.exe -q $LITMUSOPTS || echo "KIT: SB+mfence+rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/SB+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+mfences
"MFencedWR Fre MFencedWR Fre"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 mfence        | mfence        ;
 movl (y),%eax | movl (x),%eax ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat SB+mfences.t
$KIT_WRAP ./SB+mfences.exe -q $LITMUSOPTS || echo "KIT: SB+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+po+po-rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/SB+po+po-rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+po+po-rfi-po
"PodWR Fre PodWW Rfi PodRR Fre"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 movl (y),%eax | movl $1,(z)   ;
               | movl (z),%eax ;
               | movl (x),%ebx ;

exists (0:rax=0 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat SB+po+po-rfi-po.t
$KIT_WRAP ./SB+po+po-rfi-po.exe -q $LITMUSOPTS || echo "KIT: SB+po+po-rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+po+rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/SB+po+rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+po+rfi-po
"PodWR Fre Rfi PodRR Fre"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 movl (y),%eax | movl (y),%eax ;
               | movl (x),%ebx ;

exists (0:rax=0 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat SB+po+rfi-po.t
$KIT_WRAP ./SB+po+rfi-po.exe -q $LITMUSOPTS || echo "KIT: SB+po+rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi-po+po-rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/SB+rfi-po+po-rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+rfi-po+po-rfi-po
"Rfi PodRR Fre PodWW Rfi PodRR Fre"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 movl (x),%eax | movl $1,(z)   ;
 movl (y),%ebx | movl (z),%eax ;
               | movl (x),%ebx ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat SB+rfi-po+po-rfi-po.t
$KIT_WRAP ./SB+rfi-po+po-rfi-po.exe -q $LITMUSOPTS || echo "KIT: SB+rfi-po+po-rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi-pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/SB+rfi-pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+rfi-pos
"Rfi PodRR Fre Rfi PodRR Fre"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 movl (x),%eax | movl (y),%eax ;
 movl (y),%ebx | movl (x),%ebx ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat SB+rfi-pos.t
$KIT_WRAP ./SB+rfi-pos.exe -q $LITMUSOPTS || echo "KIT: SB+rfi-pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/SB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB
"PodWR Fre PodWR Fre"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 movl (y),%eax | movl (x),%eax ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat SB.t
$KIT_WRAP ./SB.exe -q $LITMUSOPTS || echo "KIT: SB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/WRC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC
"Rfe PodRW Rfe PodRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (x),%eax | movl (y),%eax ;
             | movl $1,(y)   | movl (x),%ebx ;

exists (1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat WRC.t
$KIT_WRAP ./WRC.exe -q $LITMUSOPTS || echo "KIT: WRC.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRR+2W.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/WRR+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRR+2W
"Rfe PodRR Fre PodWW Coe"

{
}
 P0          | P1            | P2          ;
 movl $2,(x) | movl (x),%eax | movl $1,(y) ;
             | movl (y),%ebx | movl $1,(x) ;

exists ([x]=2 /\ 1:rax=2 /\ 1:rbx=0)
Generated assembler
EOF
cat WRR+2W.t
$KIT_WRAP ./WRR+2W.exe -q $LITMUSOPTS || echo "KIT: WRR+2W.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRW+2W.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/WRW+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRW+2W
"Rfe PodRW Coe PodWW Coe"

{
}
 P0          | P1            | P2          ;
 movl $2,(x) | movl (x),%eax | movl $2,(y) ;
             | movl $1,(y)   | movl $1,(x) ;

exists ([x]=2 /\ [y]=2 /\ 1:rax=2)
Generated assembler
EOF
cat WRW+2W.t
$KIT_WRAP ./WRW+2W.exe -q $LITMUSOPTS || echo "KIT: WRW+2W.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRW+WR+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/WRW+WR+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRW+WR+po+mfence
"Rfe PodRW Coe MFencedWR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (x),%eax | movl $2,(y)   ;
             | movl $1,(y)   | mfence        ;
             |               | movl (x),%eax ;

exists ([y]=2 /\ 1:rax=1 /\ 2:rax=0)
Generated assembler
EOF
cat WRW+WR+po+mfence.t
$KIT_WRAP ./WRW+WR+po+mfence.exe -q $LITMUSOPTS || echo "KIT: WRW+WR+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRW+WR+po+rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/WRW+WR+po+rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRW+WR+po+rfi-po
"Rfe PodRW Coe Rfi PodRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (x),%eax | movl $2,(y)   ;
             | movl $1,(y)   | movl (y),%eax ;
             |               | movl (x),%ebx ;

exists ([y]=2 /\ 1:rax=1 /\ 2:rax=2 /\ 2:rbx=0)
Generated assembler
EOF
cat WRW+WR+po+rfi-po.t
$KIT_WRAP ./WRW+WR+po+rfi-po.exe -q $LITMUSOPTS || echo "KIT: WRW+WR+po+rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRW+WR.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/WRW+WR.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRW+WR
"Rfe PodRW Coe PodWR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (x),%eax | movl $2,(y)   ;
             | movl $1,(y)   | movl (x),%eax ;

exists ([y]=2 /\ 1:rax=1 /\ 2:rax=0)
Generated assembler
EOF
cat WRW+WR.t
$KIT_WRAP ./WRW+WR.exe -q $LITMUSOPTS || echo "KIT: WRW+WR.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WWC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64/WWC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WWC
"Rfe PodRW Rfe PodRW Coe"

{
}
 P0          | P1            | P2            ;
 movl $2,(x) | movl (x),%eax | movl (y),%eax ;
             | movl $1,(y)   | movl $1,(x)   ;

exists ([x]=2 /\ 1:rax=2 /\ 2:rax=1)
Generated assembler
EOF
cat WWC.t
$KIT_WRAP ./WWC.exe -q $LITMUSOPTS || echo "KIT: WWC.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/x86_64-linux-second.cfg -o ../stress/x86_64-linux-second/src/corpus_x86_64 corpus/x86_64/2+2W.litmus corpus/x86_64/LB.litmus corpus/x86_64/MP+po+po-rfi-po.litmus corpus/x86_64/MP.litmus corpus/x86_64/R+po+mfence.litmus corpus/x86_64/R+po+po-rfi-po.litmus corpus/x86_64/R+po+rfi-po.litmus corpus/x86_64/R.litmus corpus/x86_64/RWC+po+mfence.litmus corpus/x86_64/RWC+po+rfi-po.litmus corpus/x86_64/RWC.litmus corpus/x86_64/S.litmus corpus/x86_64/SB+mfence+po-rfi-po.litmus corpus/x86_64/SB+mfence+po.litmus corpus/x86_64/SB+mfence+rfi-po.litmus corpus/x86_64/SB+mfences.litmus corpus/x86_64/SB+po+po-rfi-po.litmus corpus/x86_64/SB+po+rfi-po.litmus corpus/x86_64/SB+rfi-po+po-rfi-po.litmus corpus/x86_64/SB+rfi-pos.litmus corpus/x86_64/SB.litmus corpus/x86_64/WRC.litmus corpus/x86_64/WRR+2W.litmus corpus/x86_64/WRW+2W.litmus corpus/x86_64/WRW+WR+po+mfence.litmus corpus/x86_64/WRW+WR+po+rfi-po.litmus corpus/x86_64/WRW+WR.litmus corpus/x86_64/WWC.litmus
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
