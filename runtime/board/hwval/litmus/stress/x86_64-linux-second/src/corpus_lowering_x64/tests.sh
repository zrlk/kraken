#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/2+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W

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

if [ ! -f IRIW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/IRIW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 IRIW

{
}
 P0            | P1          | P2            | P3          ;
 movl (x),%eax | movl $1,(y) | movl (y),%eax | movl $1,(x) ;
 movl (y),%ebx |             | movl (x),%ebx |             ;

exists (0:rax=1 /\ 0:rbx=0 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat IRIW.t
$KIT_WRAP ./IRIW.exe -q $LITMUSOPTS || echo "KIT: IRIW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/ISA2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ISA2

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (y),%eax | movl (z),%eax ;
 movl $1,(y) | movl $1,(z)   | movl (x),%ebx ;

exists (1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat ISA2.t
$KIT_WRAP ./ISA2.exe -q $LITMUSOPTS || echo "KIT: ISA2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/LB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB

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

if [ ! -f MP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP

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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/R+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+po+mfence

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

if [ ! -f R+po+poana.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/R+po+poana.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+po+poana

{
}
 P0          | P1             ;
 movl $1,(x) | movl $2,%eax   ;
 movl $1,(y) | xchgl (y),%eax ;
             | movl (x),%ebx  ;

exists ([y]=2 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat R+po+poana.t
$KIT_WRAP ./R+po+poana.exe -q $LITMUSOPTS || echo "KIT: R+po+poana.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/R.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R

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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/RWC+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 RWC+po+mfence

{
}
 P0            | P1            | P2          ;
 movl (x),%eax | movl $1,(y)   | movl $1,(x) ;
 movl (y),%ebx | mfence        |             ;
               | movl (x),%eax |             ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rax=0)
Generated assembler
EOF
cat RWC+po+mfence.t
$KIT_WRAP ./RWC+po+mfence.exe -q $LITMUSOPTS || echo "KIT: RWC+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/RWC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 RWC

{
}
 P0            | P1            | P2          ;
 movl (x),%eax | movl $1,(y)   | movl $1,(x) ;
 movl (y),%ebx | movl (x),%eax |             ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rax=0)
Generated assembler
EOF
cat RWC.t
$KIT_WRAP ./RWC.exe -q $LITMUSOPTS || echo "KIT: RWC.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/S.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S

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

if [ ! -f SB+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+mfence+po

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

if [ ! -f SB+mfence+poana.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB+mfence+poana.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+mfence+poana

{
}
 P0            | P1             ;
 movl $1,(x)   | movl $1,%eax   ;
 mfence        | xchgl (y),%eax ;
 movl (y),%eax | movl (x),%ebx  ;

exists (0:rax=0 /\ 1:rax=0 /\ 1:rbx=0)
Generated assembler
EOF
cat SB+mfence+poana.t
$KIT_WRAP ./SB+mfence+poana.exe -q $LITMUSOPTS || echo "KIT: SB+mfence+poana.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+mfences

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

if [ ! -f SB+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+po+mfence
"SB control: no fence on one side (fence st = nothing does not order W->R)"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 movl (y),%ecx | mfence        ;
               | movl (x),%ecx ;

exists (0:rcx=0 /\ 1:rcx=0)
Generated assembler
EOF
cat SB+po+mfence.t
$KIT_WRAP ./SB+po+mfence.exe -q $LITMUSOPTS || echo "KIT: SB+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+po+poana.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB+po+poana.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+po+poana

{
}
 P0            | P1             ;
 movl $1,(x)   | movl $1,%eax   ;
 movl (y),%eax | xchgl (y),%eax ;
               | movl (x),%ebx  ;

exists (0:rax=0 /\ 1:rax=0 /\ 1:rbx=0)
Generated assembler
EOF
cat SB+po+poana.t
$KIT_WRAP ./SB+po+poana.exe -q $LITMUSOPTS || echo "KIT: SB+po+poana.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+poanas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB+poanas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+poanas

{
}
 P0             | P1             ;
 movl $1,%eax   | movl $1,%eax   ;
 xchgl (x),%eax | xchgl (y),%eax ;
 movl (y),%ebx  | movl (x),%ebx  ;

exists (0:rax=0 /\ 0:rbx=0 /\ 1:rax=0 /\ 1:rbx=0)
Generated assembler
EOF
cat SB+poanas.t
$KIT_WRAP ./SB+poanas.exe -q $LITMUSOPTS || echo "KIT: SB+poanas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB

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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/WRC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC

{
}
 P0            | P1            | P2          ;
 movl (x),%eax | movl (y),%eax | movl $1,(x) ;
 movl $1,(y)   | movl (x),%ebx |             ;

exists (0:rax=1 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat WRC.t
$KIT_WRAP ./WRC.exe -q $LITMUSOPTS || echo "KIT: WRC.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/x86_64-linux-second.cfg -o ../stress/x86_64-linux-second/src/corpus_lowering_x64 corpus/lowering/x64/2+2W+cmpxchgs.litmus corpus/lowering/x64/2+2W.litmus corpus/lowering/x64/CAS16+cmpxchg16bs.litmus corpus/lowering/x64/CoRR+cmpxchg.litmus corpus/lowering/x64/CoRR16+movdqa.litmus corpus/lowering/x64/CoWW+movdqa+cmpxchg16b.litmus corpus/lowering/x64/IRIW+cmpxchgs.litmus corpus/lowering/x64/IRIW.litmus corpus/lowering/x64/ISA2.litmus corpus/lowering/x64/LB+cmpxchgs.litmus corpus/lowering/x64/LB.litmus corpus/lowering/x64/MP+cmpxchg+po.litmus corpus/lowering/x64/MP+po+cmpxchg-fail.litmus corpus/lowering/x64/MP+po+cmpxchg.litmus corpus/lowering/x64/MP+po+cmpxchg16b.litmus corpus/lowering/x64/MP+po+movdqa-flag.litmus corpus/lowering/x64/MP.litmus corpus/lowering/x64/MP16+cmpxchg16b+movdqa.litmus corpus/lowering/x64/MP16+movdqa+po.litmus corpus/lowering/x64/R+po+cmpxchg.litmus corpus/lowering/x64/R+po+mfence.litmus corpus/lowering/x64/R+po+poana.litmus corpus/lowering/x64/R.litmus corpus/lowering/x64/RWC+po+mfence.litmus corpus/lowering/x64/RWC.litmus corpus/lowering/x64/S.litmus corpus/lowering/x64/SB+cmpxchg-fail+mfence.litmus corpus/lowering/x64/SB+cmpxchg-fails.litmus corpus/lowering/x64/SB+cmpxchg16b+mfence.litmus corpus/lowering/x64/SB+cmpxchg16b-fail+mfence.litmus corpus/lowering/x64/SB+cmpxchgs.litmus corpus/lowering/x64/SB+mfence+po.litmus corpus/lowering/x64/SB+mfence+poana.litmus corpus/lowering/x64/SB+mfences.litmus corpus/lowering/x64/SB+po+mfence.litmus corpus/lowering/x64/SB+po+poana.litmus corpus/lowering/x64/SB+poanas.litmus corpus/lowering/x64/SB.litmus corpus/lowering/x64/SB16+mfences.litmus corpus/lowering/x64/SB16+movdqas.litmus corpus/lowering/x64/Treiber+cmpxchg+mov-addr.litmus corpus/lowering/x64/Treiber+cmpxchg+mov-po.litmus corpus/lowering/x64/TreiberPop+cmpxchg+mov-addr-cmpxchg.litmus corpus/lowering/x64/WRC.litmus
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
