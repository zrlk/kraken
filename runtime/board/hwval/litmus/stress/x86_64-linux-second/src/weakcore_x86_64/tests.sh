#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f CASAtomic.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/CASAtomic.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CASAtomic

{
 uint64_t x=0;
}
 P0                      | P1                      ;
 movq $0,%rax            | movq $0,%rax            ;
 movq $1,%r11            | movq $2,%r11            ;
 lock; cmpxchgq (x),%r11 | lock; cmpxchgq (x),%r11 ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat CASAtomic.t
$KIT_WRAP ./CASAtomic.exe -q $LITMUSOPTS || echo "KIT: CASAtomic.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRR.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/CoRR.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoRR

{
 uint64_t x=0;
}
 P0          | P1            ;
 movq $1,(x) | movq (x),%rax ;
             | movq (x),%rbx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat CoRR.t
$KIT_WRAP ./CoRR.exe -q $LITMUSOPTS || echo "KIT: CoRR.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/IRIW+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 IRIW+mfence

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0          | P1          | P2            | P3            ;
 movq $1,(x) | movq $1,(y) | movq (x),%rax | movq (y),%rax ;
             |             | mfence        | mfence        ;
             |             | movq (y),%rbx | movq (x),%rbx ;

exists (2:rax=1 /\ 2:rbx=0 /\ 3:rax=1 /\ 3:rbx=0)
Generated assembler
EOF
cat IRIW+mfence.t
$KIT_WRAP ./IRIW+mfence.exe -q $LITMUSOPTS || echo "KIT: IRIW+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/IRIW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 IRIW

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0          | P1          | P2            | P3            ;
 movq $1,(x) | movq $1,(y) | movq (x),%rax | movq (y),%rax ;
             |             | movq (y),%rbx | movq (x),%rbx ;

exists (2:rax=1 /\ 2:rbx=0 /\ 3:rax=1 /\ 3:rbx=0)
Generated assembler
EOF
cat IRIW.t
$KIT_WRAP ./IRIW.exe -q $LITMUSOPTS || echo "KIT: IRIW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/LB+cas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+cas

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0                      | P1                      ;
 movq (x),%rsi           | movq (y),%rsi           ;
 movq $0,%rax            | movq $0,%rax            ;
 movq $1,%r11            | movq $1,%r11            ;
 lock; cmpxchgq (y),%r11 | lock; cmpxchgq (x),%r11 ;

exists (0:rsi=1 /\ 1:rsi=1)
Generated assembler
EOF
cat LB+cas.t
$KIT_WRAP ./LB+cas.exe -q $LITMUSOPTS || echo "KIT: LB+cas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+xadd.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/LB+xadd.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+xadd

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0                | P1                ;
 movq (x),%rsi     | movq (y),%rsi     ;
 lock; addq $1,(y) | lock; addq $1,(x) ;

exists (0:rsi=1 /\ 1:rsi=1)
Generated assembler
EOF
cat LB+xadd.t
$KIT_WRAP ./LB+xadd.exe -q $LITMUSOPTS || echo "KIT: LB+xadd.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/LB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0            | P1            ;
 movq (y),%rax | movq (x),%rax ;
 movq $1,(x)   | movq $1,(y)   ;

exists (0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat LB.t
$KIT_WRAP ./LB.exe -q $LITMUSOPTS || echo "KIT: LB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+cas+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/MP+cas+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+cas+po

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0                      | P1            ;
 movq $1,(x)             | movq (y),%rax ;
 movq $0,%rax            | movq (x),%rsi ;
 movq $1,%r11            |               ;
 lock; cmpxchgq (y),%r11 |               ;

exists (1:rax=1 /\ 1:rsi=0)
Generated assembler
EOF
cat MP+cas+po.t
$KIT_WRAP ./MP+cas+po.exe -q $LITMUSOPTS || echo "KIT: MP+cas+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+xadd+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/MP+xadd+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+xadd+po

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0                | P1            ;
 movq $1,(x)       | movq (y),%rax ;
 lock; addq $1,(y) | movq (x),%rsi ;

exists (1:rax=1 /\ 1:rsi=0)
Generated assembler
EOF
cat MP+xadd+po.t
$KIT_WRAP ./MP+xadd+po.exe -q $LITMUSOPTS || echo "KIT: MP+xadd+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0          | P1            ;
 movq $1,(x) | movq (y),%rax ;
 movq $1,(y) | movq (x),%rbx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat MP.t
$KIT_WRAP ./MP.exe -q $LITMUSOPTS || echo "KIT: MP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+cas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/SB+cas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+cas

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0                      | P1                      ;
 movq $0,%rax            | movq $0,%rax            ;
 movq $1,%r11            | movq $1,%r11            ;
 lock; cmpxchgq (x),%r11 | lock; cmpxchgq (y),%r11 ;
 movq (y),%rsi           | movq (x),%rsi           ;

exists (0:rsi=0 /\ 1:rsi=0)
Generated assembler
EOF
cat SB+cas.t
$KIT_WRAP ./SB+cas.exe -q $LITMUSOPTS || echo "KIT: SB+cas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+cmpxchg-fails.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/SB+cmpxchg-fails.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+cmpxchg-fails

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0                      | P1                      ;
 movq $1,(x)             | movq $1,(y)             ;
 movq $5,%rax            | movq $5,%rax            ;
 movq $2,%r11            | movq $2,%r11            ;
 lock; cmpxchgq (y),%r11 | lock; cmpxchgq (x),%r11 ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat SB+cmpxchg-fails.t
$KIT_WRAP ./SB+cmpxchg-fails.exe -q $LITMUSOPTS || echo "KIT: SB+cmpxchg-fails.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/SB+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+mfence

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0            | P1            ;
 movq $1,(x)   | movq $1,(y)   ;
 mfence        | mfence        ;
 movq (y),%rax | movq (x),%rax ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat SB+mfence.t
$KIT_WRAP ./SB+mfence.exe -q $LITMUSOPTS || echo "KIT: SB+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi-pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/SB+rfi-pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+rfi-pos

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0            | P1            ;
 movq $1,(x)   | movq $1,(y)   ;
 movq (x),%rax | movq (y),%rax ;
 movq (y),%rsi | movq (x),%rsi ;

exists (0:rax=1 /\ 0:rsi=0 /\ 1:rax=1 /\ 1:rsi=0)
Generated assembler
EOF
cat SB+rfi-pos.t
$KIT_WRAP ./SB+rfi-pos.exe -q $LITMUSOPTS || echo "KIT: SB+rfi-pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+xadd.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/SB+xadd.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+xadd

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0                | P1                ;
 lock; addq $1,(x) | lock; addq $1,(y) ;
 movq (y),%rsi     | movq (x),%rsi     ;

exists (0:rsi=0 /\ 1:rsi=0)
Generated assembler
EOF
cat SB+xadd.t
$KIT_WRAP ./SB+xadd.exe -q $LITMUSOPTS || echo "KIT: SB+xadd.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/SB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0            | P1            ;
 movq $1,(x)   | movq $1,(y)   ;
 movq (y),%rax | movq (x),%rax ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat SB.t
$KIT_WRAP ./SB.exe -q $LITMUSOPTS || echo "KIT: SB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SWPAtomic.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/SWPAtomic.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SWPAtomic

{
 uint64_t x=0;
}
 P0             | P1             ;
 movq $1,%rax   | movq $2,%rax   ;
 xchgq %rax,(x) | xchgq %rax,(x) ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat SWPAtomic.t
$KIT_WRAP ./SWPAtomic.exe -q $LITMUSOPTS || echo "KIT: SWPAtomic.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+cmpxchgdata.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/WRC+cmpxchgdata.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC+cmpxchgdata

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0          | P1                      | P2            ;
 movq $1,(x) | movq (x),%rbx           | movq (y),%rax ;
             | movq $0,%rax            | movq (x),%rbx ;
             | lock; cmpxchgq (y),%rbx |               ;

exists (1:rbx=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat WRC+cmpxchgdata.t
$KIT_WRAP ./WRC+cmpxchgdata.exe -q $LITMUSOPTS || echo "KIT: WRC+cmpxchgdata.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+xchgdata.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/WRC+xchgdata.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC+xchgdata

{
 uint64_t x=0;
 uint64_t y=0;
}
 P0          | P1             | P2            ;
 movq $1,(x) | movq (x),%rax  | movq (y),%rax ;
             | xchgq %rax,(y) | movq (x),%rbx ;

exists (2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat WRC+xchgdata.t
$KIT_WRAP ./WRC+xchgdata.exe -q $LITMUSOPTS || echo "KIT: WRC+xchgdata.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f XADDValue.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/x86_64/XADDValue.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 XADDValue

{
 uint64_t x=0;
}
 P0                | P1                ;
 lock; addq $1,(x) | lock; addq $2,(x) ;

exists ([x]=1)
Generated assembler
EOF
cat XADDValue.t
$KIT_WRAP ./XADDValue.exe -q $LITMUSOPTS || echo "KIT: XADDValue.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/x86_64-linux-second.cfg -o ../stress/x86_64-linux-second/src/weakcore_x86_64 weakcore/x86_64/CASAtomic.litmus weakcore/x86_64/CoRR.litmus weakcore/x86_64/IRIW+mfence.litmus weakcore/x86_64/IRIW.litmus weakcore/x86_64/LB+cas.litmus weakcore/x86_64/LB+xadd.litmus weakcore/x86_64/LB.litmus weakcore/x86_64/MP+cas+po.litmus weakcore/x86_64/MP+xadd+po.litmus weakcore/x86_64/MP.litmus weakcore/x86_64/SB+cas.litmus weakcore/x86_64/SB+cmpxchg-fails.litmus weakcore/x86_64/SB+mfence.litmus weakcore/x86_64/SB+rfi-pos.litmus weakcore/x86_64/SB+xadd.litmus weakcore/x86_64/SB.litmus weakcore/x86_64/SWPAtomic.litmus weakcore/x86_64/WRC+cmpxchgdata.litmus weakcore/x86_64/WRC+xchgdata.litmus weakcore/x86_64/XADDValue.litmus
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
