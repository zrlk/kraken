#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+nt-sfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/hand/2+2W+nt-sfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+nt-sfences
"2+2W with NT first stores and sfence"

{
 0:rax=x;
 1:rbx=y;
}
 P0                  | P1                  ;
 movl $2,%ebx        | movl $2,%ecx        ;
 movntil %ebx,(%rax) | movntil %ecx,(%rbx) ;
 sfence              | sfence              ;
 movl $1,(y)         | movl $1,(x)         ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+nt-sfences.t
$KIT_WRAP ./2+2W+nt-sfences.exe -q $LITMUSOPTS || echo "KIT: 2+2W+nt-sfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRR+nt.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/hand/CoRR+nt.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoRR+nt
"Coherence: reads of an NT store do not go back in time"

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl (x),%ebx ;
 movntil %ebx,(%rax) | movl (x),%ecx ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat CoRR+nt.t
$KIT_WRAP ./CoRR+nt.exe -q $LITMUSOPTS || echo "KIT: CoRR+nt.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoWR+nt.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/hand/CoWR+nt.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoWR+nt
"Coherence: a thread reads its own NT store"

{
 0:rax=x;
}
 P0                  ;
 movl $1,%ebx        ;
 movntil %ebx,(%rax) ;
 movl (x),%ecx       ;

exists (0:rcx=0)
Generated assembler
EOF
cat CoWR+nt.t
$KIT_WRAP ./CoWR+nt.exe -q $LITMUSOPTS || echo "KIT: CoWR+nt.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoWW+nt.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/hand/CoWW+nt.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoWW+nt
"Coherence: an NT store and a later plain store to the same location"

{
 0:rax=x;
}
 P0                  ;
 movl $1,%ebx        ;
 movntil %ebx,(%rax) ;
 movl $2,(x)         ;

exists ([x]=1)
Generated assembler
EOF
cat CoWW+nt.t
$KIT_WRAP ./CoWW+nt.exe -q $LITMUSOPTS || echo "KIT: CoWW+nt.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+nt-lfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/hand/MP+nt-lfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+nt-lfence+po
"NT data, lfence, plain flag: lfence does not order the NT store"

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | movl (x),%ecx ;
 lfence              |               ;
 movl $1,(y)         |               ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+nt-lfence+po.t
$KIT_WRAP ./MP+nt-lfence+po.exe -q $LITMUSOPTS || echo "KIT: MP+nt-lfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+nt-mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/hand/MP+nt-mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+nt-mfence+po
"NT data, mfence, plain flag"

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | movl (x),%ecx ;
 mfence              |               ;
 movl $1,(y)         |               ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+nt-mfence+po.t
$KIT_WRAP ./MP+nt-mfence+po.exe -q $LITMUSOPTS || echo "KIT: MP+nt-mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+nt-sfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/hand/MP+nt-sfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+nt-sfence+po
"NT data, sfence, plain flag: sfence orders the NT store before the flag"

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | movl (x),%ecx ;
 sfence              |               ;
 movl $1,(y)         |               ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+nt-sfence+po.t
$KIT_WRAP ./MP+nt-sfence+po.exe -q $LITMUSOPTS || echo "KIT: MP+nt-sfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+nt-sfence-nt+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/hand/MP+nt-sfence-nt+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+nt-sfence-nt+po
"NT data, sfence, NT flag"

{
 0:rax=x; 0:rdx=y;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | movl (x),%ecx ;
 sfence              |               ;
 movntil %ebx,(%rdx) |               ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+nt-sfence-nt+po.t
$KIT_WRAP ./MP+nt-sfence-nt+po.exe -q $LITMUSOPTS || echo "KIT: MP+nt-sfence-nt+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+nt-xchg+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/hand/MP+nt-xchg+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+nt-xchg+po
"NT data, flag set by xchg (locked): the locked op orders the NT store"

{
 0:rax=x; 0:rdx=1;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | movl (x),%ecx ;
 xchgl %edx,(y)      |               ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+nt-xchg+po.t
$KIT_WRAP ./MP+nt-xchg+po.exe -q $LITMUSOPTS || echo "KIT: MP+nt-xchg+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+nt-mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/hand/SB+nt-mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+nt-mfences
"SB with NT stores and mfence"

{
 0:rax=x;
 1:rax=y;
}
 P0                  | P1                  ;
 movl $1,%ebx        | movl $1,%ebx        ;
 movntil %ebx,(%rax) | movntil %ebx,(%rax) ;
 mfence              | mfence              ;
 movl (y),%ecx       | movl (x),%ecx       ;

exists (0:rcx=0 /\ 1:rcx=0)
Generated assembler
EOF
cat SB+nt-mfences.t
$KIT_WRAP ./SB+nt-mfences.exe -q $LITMUSOPTS || echo "KIT: SB+nt-mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+nt-sfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/hand/SB+nt-sfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+nt-sfences
"SB with NT stores and sfence: sfence does not order W->R"

{
 0:rax=x;
 1:rax=y;
}
 P0                  | P1                  ;
 movl $1,%ebx        | movl $1,%ebx        ;
 movntil %ebx,(%rax) | movntil %ebx,(%rax) ;
 sfence              | sfence              ;
 movl (y),%ecx       | movl (x),%ecx       ;

exists (0:rcx=0 /\ 1:rcx=0)
Generated assembler
EOF
cat SB+nt-sfences.t
$KIT_WRAP ./SB+nt-sfences.exe -q $LITMUSOPTS || echo "KIT: SB+nt-sfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f movntiq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/hand/movntiq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 movntiq
"A 64-bit NT store"

{
 int64_t x=0;
 0:rax=x;
}
 P0                  | P1            ;
 movq $-1,%rbx       | movq (x),%rcx ;
 movntiq %rbx,(%rax) |               ;

exists (1:rcx=-1)
Generated assembler
EOF
cat movntiq.t
$KIT_WRAP ./movntiq.exe -q $LITMUSOPTS || echo "KIT: movntiq.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/x86_64-linux-second.cfg -o ../stress/x86_64-linux-second/src/corpus_x86_64-nt_hand corpus/x86_64-nt/hand/2+2W+nt-sfences.litmus corpus/x86_64-nt/hand/CoRR+nt.litmus corpus/x86_64-nt/hand/CoWR+nt.litmus corpus/x86_64-nt/hand/CoWW+nt.litmus corpus/x86_64-nt/hand/MP+nt-lfence+po.litmus corpus/x86_64-nt/hand/MP+nt-mfence+po.litmus corpus/x86_64-nt/hand/MP+nt-sfence+po.litmus corpus/x86_64-nt/hand/MP+nt-sfence-nt+po.litmus corpus/x86_64-nt/hand/MP+nt-xchg+po.litmus corpus/x86_64-nt/hand/SB+nt-mfences.litmus corpus/x86_64-nt/hand/SB+nt-sfences.litmus corpus/x86_64-nt/hand/movntiq.litmus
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
