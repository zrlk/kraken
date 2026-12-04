#!/bin/sh
# litmus7-style driver: ./tests.sh [options for every test]
LITMUSOPTS="${@:-$LITMUSOPTS}"
date
# CPU flags a test needs (a test is skipped, and says so, if one is absent)
kit_flags=" $(awk -F: '/^flags/ {print $2; exit}' /proc/cpuinfo) "
kit_has() { case "$kit_flags" in *" $1 "*) return 0;; *) return 1;; esac; }

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/2+2W+cmpxchgs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+cmpxchgs
"2+2W: lock cmpxchg 0->2 on one location, then a plain store to the other"
{
}
 P0                     | P1                     ;
 movl $0,%eax           | movl $0,%eax           ;
 movl $2,%ebx           | movl $2,%ebx           ;
 lock cmpxchgl %ebx,(x) | lock cmpxchgl %ebx,(y) ;
 movl $1,(y)            | movl $1,(x)            ;
exists (x=2 /\ y=2)
EOF
$KIT_WRAP ./2+2W+cmpxchgs.exe -q $LITMUSOPTS || echo "KIT: 2+2W+cmpxchgs.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/CAS16+cmpxchg16bs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CAS16+cmpxchg16bs
"two lock cmpxchg16b from (0,0) on one record: exactly one succeeds; the loser reads the winner's record into rdx:rax"
{
__int128 rec;
0:rax=0; 0:rdx=0; 0:rbx=1; 0:rcx=1;
1:rax=0; 1:rdx=0; 1:rbx=2; 1:rcx=2;
}
 P0                    | P1                    ;
 lock cmpxchg16b (rec) | lock cmpxchg16b (rec) ;
locations [rec;]
exists (0:rax=0 /\ 1:rax=0)
EOF
if kit_has cx16; then $KIT_WRAP ./CAS16+cmpxchg16bs.exe -q $LITMUSOPTS || echo "KIT: CAS16+cmpxchg16bs.exe exit status $?"; else echo "KIT: CAS16+cmpxchg16bs.exe skipped: the CPU lacks cx16 (cmpxchg16b)"; fi

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/CoRR+cmpxchg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoRR+cmpxchg
"CoRR: a lock cmpxchg 1->2 between two stores; reader sees coherence order"
{
}
 P0                     | P1            ;
 movl $1,(x)            | movl (x),%ecx ;
 movl $1,%eax           | movl (x),%edx ;
 movl $2,%ebx           |               ;
 lock cmpxchgl %ebx,(x) |               ;
 movl $3,(x)            |               ;
exists (1:rcx=3 /\ 1:rdx=2 \/ 1:rcx=2 /\ 1:rdx=1)
EOF
$KIT_WRAP ./CoRR+cmpxchg.exe -q $LITMUSOPTS || echo "KIT: CoRR+cmpxchg.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/CoRR16+movdqa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoRR16+movdqa
"CoRR: two 16-byte movdqa stores; the reader's two movdqa loads follow coherence and are never torn"
{
__int128 rec;
0:xmm0=0x10000000000000001; 0:xmm1=0x20000000000000002;
}
 P0                 | P1                 ;
 movdqa %xmm0,(rec) | movdqa (rec),%xmm2 ;
 movdqa %xmm1,(rec) | movdqa (rec),%xmm3 ;
exists (1:xmm2=0x20000000000000002 /\ 1:xmm3=0x10000000000000001)
EOF
$KIT_WRAP ./CoRR16+movdqa.exe -q $LITMUSOPTS || echo "KIT: CoRR16+movdqa.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/CoWW+movdqa+cmpxchg16b.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoWW+movdqa+cmpxchg16b
"movdqa store (1,1) vs lock cmpxchg16b (0,0)->(2,2) on one record: the cmpxchg16b reads a whole record; the movdqa store is last either way"
{
__int128 rec;
0:xmm0=0x10000000000000001;
1:rax=0; 1:rdx=0; 1:rbx=2; 1:rcx=2;
}
 P0                 | P1                    ;
 movdqa %xmm0,(rec) | lock cmpxchg16b (rec) ;
locations [rec;]
exists (1:rax=1 /\ 1:rdx=0 \/ 1:rax=0 /\ 1:rdx=1)
EOF
if kit_has cx16; then $KIT_WRAP ./CoWW+movdqa+cmpxchg16b.exe -q $LITMUSOPTS || echo "KIT: CoWW+movdqa+cmpxchg16b.exe exit status $?"; else echo "KIT: CoWW+movdqa+cmpxchg16b.exe skipped: the CPU lacks cx16 (cmpxchg16b)"; fi

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/IRIW+cmpxchgs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 IRIW+cmpxchgs
"IRIW: the writes are lock cmpxchg 0->1; plain readers"
{
}
 P0                     | P1            | P2                     | P3            ;
 movl $0,%eax           | movl (x),%ecx | movl $0,%eax           | movl (y),%ecx ;
 movl $1,%ebx           | movl (y),%edx | movl $1,%ebx           | movl (x),%edx ;
 lock cmpxchgl %ebx,(x) |               | lock cmpxchgl %ebx,(y) |               ;
exists (1:rcx=1 /\ 1:rdx=0 /\ 3:rcx=1 /\ 3:rdx=0)
EOF
$KIT_WRAP ./IRIW+cmpxchgs.exe -q $LITMUSOPTS || echo "KIT: IRIW+cmpxchgs.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/LB+cmpxchgs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+cmpxchgs
"LB: load, then lock cmpxchg 0->1 on the other location"
{
}
 P0                     | P1                     ;
 movl (x),%ecx          | movl (y),%ecx          ;
 movl $0,%eax           | movl $0,%eax           ;
 movl $1,%ebx           | movl $1,%ebx           ;
 lock cmpxchgl %ebx,(y) | lock cmpxchgl %ebx,(x) ;
exists (0:rcx=1 /\ 1:rcx=1)
EOF
$KIT_WRAP ./LB+cmpxchgs.exe -q $LITMUSOPTS || echo "KIT: LB+cmpxchgs.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/MP+cmpxchg+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+cmpxchg+po
"MP: store data, link the flag by lock cmpxchg 0->1; reader: plain loads"
{
}
 P0                     | P1            ;
 movl $1,(x)            | movl (y),%ecx ;
 movl $0,%eax           | movl (x),%edx ;
 movl $1,%ebx           |               ;
 lock cmpxchgl %ebx,(y) |               ;
exists (1:rcx=1 /\ 1:rdx=0)
EOF
$KIT_WRAP ./MP+cmpxchg+po.exe -q $LITMUSOPTS || echo "KIT: MP+cmpxchg+po.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/MP+po+cmpxchg-fail.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+po+cmpxchg-fail
"MP: plain stores; reader: failing lock cmpxchg on the flag (comparand 5) reads it, then load data"
{
}
 P0          | P1                     ;
 movl $1,(x) | movl $5,%eax           ;
 movl $1,(y) | movl $6,%ebx           ;
             | lock cmpxchgl %ebx,(y) ;
             | movl (x),%edx          ;
exists (1:rax=1 /\ 1:rdx=0)
EOF
$KIT_WRAP ./MP+po+cmpxchg-fail.exe -q $LITMUSOPTS || echo "KIT: MP+po+cmpxchg-fail.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/MP+po+cmpxchg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+po+cmpxchg
"MP: plain stores; reader: lock cmpxchg 1->2 on the flag, then load data"
{
}
 P0          | P1                     ;
 movl $1,(x) | movl $1,%eax           ;
 movl $1,(y) | movl $2,%ebx           ;
             | lock cmpxchgl %ebx,(y) ;
             | movl (x),%edx          ;
exists (1:rax=1 /\ 1:rdx=0)
EOF
$KIT_WRAP ./MP+po+cmpxchg.exe -q $LITMUSOPTS || echo "KIT: MP+po+cmpxchg.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/MP+po+cmpxchg16b.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+po+cmpxchg16b
"MP: data store, then lock cmpxchg16b (0,0)->(1,1) as the flag; reader: movdqa, then data"
{
__int128 rec; uint32_t x;
0:rax=0; 0:rdx=0; 0:rbx=1; 0:rcx=1;
}
 P0                    | P1                 ;
 movl $1,(x)           | movdqa (rec),%xmm2 ;
 lock cmpxchg16b (rec) | movl (x),%eax      ;
exists (1:xmm2=0x10000000000000001 /\ 1:rax=0)
EOF
if kit_has cx16; then $KIT_WRAP ./MP+po+cmpxchg16b.exe -q $LITMUSOPTS || echo "KIT: MP+po+cmpxchg16b.exe exit status $?"; else echo "KIT: MP+po+cmpxchg16b.exe skipped: the CPU lacks cx16 (cmpxchg16b)"; fi

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/MP+po+movdqa-flag.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+po+movdqa-flag
"MP: data store, then the 16-byte record as the flag (movdqa); reader: movdqa, then data"
{
__int128 rec; uint32_t x;
0:xmm0=0x10000000000000001;
}
 P0                 | P1                 ;
 movl $1,(x)        | movdqa (rec),%xmm1 ;
 movdqa %xmm0,(rec) | movl (x),%eax      ;
exists (1:xmm1=0x10000000000000001 /\ 1:rax=0)
EOF
$KIT_WRAP ./MP+po+movdqa-flag.exe -q $LITMUSOPTS || echo "KIT: MP+po+movdqa-flag.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/MP16+cmpxchg16b+movdqa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP16+cmpxchg16b+movdqa
"lock cmpxchg16b (0,0)->(1,1) vs a movdqa load: the load sees a whole record"
{
__int128 rec;
0:rax=0; 0:rdx=0; 0:rbx=1; 0:rcx=1;
}
 P0                    | P1                 ;
 lock cmpxchg16b (rec) | movdqa (rec),%xmm2 ;
exists (not (1:xmm2=0 \/ 1:xmm2=0x10000000000000001))
EOF
if kit_has cx16; then $KIT_WRAP ./MP16+cmpxchg16b+movdqa.exe -q $LITMUSOPTS || echo "KIT: MP16+cmpxchg16b+movdqa.exe exit status $?"; else echo "KIT: MP16+cmpxchg16b+movdqa.exe skipped: the CPU lacks cx16 (cmpxchg16b)"; fi

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/MP16+movdqa+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP16+movdqa+po
"MP: aligned 16-byte movdqa store of the record, then a flag; reader: flag, then movdqa load"
{
__int128 rec; uint32_t f;
0:xmm0=0x10000000000000001;
}
 P0                 | P1                 ;
 movdqa %xmm0,(rec) | movl (f),%eax      ;
 movl $1,(f)        | movdqa (rec),%xmm1 ;
exists (1:rax=1 /\ 1:xmm1=0)
EOF
$KIT_WRAP ./MP16+movdqa+po.exe -q $LITMUSOPTS || echo "KIT: MP16+movdqa+po.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/R+po+cmpxchg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+po+cmpxchg
"R: P1 stores y then lock cmpxchg on z as the full fence, then loads x"
{
}
 P0          | P1                     ;
 movl $1,(x) | movl $2,(y)            ;
 movl $1,(y) | movl $0,%eax           ;
             | movl $1,%ebx           ;
             | lock cmpxchgl %ebx,(z) ;
             | movl (x),%ecx          ;
exists (y=2 /\ 1:rcx=0)
EOF
$KIT_WRAP ./R+po+cmpxchg.exe -q $LITMUSOPTS || echo "KIT: R+po+cmpxchg.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB+cmpxchg-fail+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+cmpxchg-fail+mfence
"SB: failing lock cmpxchg as the fence on one side, mfence on the other"
{
}
 P0                     | P1            ;
 movl $1,(x)            | movl $1,(y)   ;
 movl $5,%eax           | mfence        ;
 movl $6,%ebx           | movl (x),%ecx ;
 lock cmpxchgl %ebx,(z) |               ;
 movl (y),%ecx          |               ;
exists (0:rcx=0 /\ 1:rcx=0)
EOF
$KIT_WRAP ./SB+cmpxchg-fail+mfence.exe -q $LITMUSOPTS || echo "KIT: SB+cmpxchg-fail+mfence.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB+cmpxchg-fails.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+cmpxchg-fails
"SB: store, failing lock cmpxchg on a third location, load. A failed locked cmpxchg is still a full fence"
{
}
 P0                     | P1                     ;
 movl $1,(x)            | movl $1,(y)            ;
 movl $5,%eax           | movl $5,%eax           ;
 movl $6,%ebx           | movl $6,%ebx           ;
 lock cmpxchgl %ebx,(z) | lock cmpxchgl %ebx,(w) ;
 movl (y),%ecx          | movl (x),%ecx          ;
exists (0:rcx=0 /\ 1:rcx=0)
EOF
$KIT_WRAP ./SB+cmpxchg-fails.exe -q $LITMUSOPTS || echo "KIT: SB+cmpxchg-fails.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB+cmpxchg16b+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+cmpxchg16b+mfence
"SB: lock cmpxchg16b (0,0)->(1,1) on a, then load y; P1: store y, mfence, movdqa a. A locked instruction is a full fence"
{
__int128 a; uint32_t y;
0:rax=0; 0:rdx=0; 0:rbx=1; 0:rcx=1;
}
 P0                  | P1               ;
 lock cmpxchg16b (a) | movl $1,(y)      ;
 movl (y),%esi       | mfence           ;
                     | movdqa (a),%xmm2 ;
exists (0:rsi=0 /\ 1:xmm2=0)
EOF
if kit_has cx16; then $KIT_WRAP ./SB+cmpxchg16b+mfence.exe -q $LITMUSOPTS || echo "KIT: SB+cmpxchg16b+mfence.exe exit status $?"; else echo "KIT: SB+cmpxchg16b+mfence.exe skipped: the CPU lacks cx16 (cmpxchg16b)"; fi

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB+cmpxchg16b-fail+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+cmpxchg16b-fail+mfence
"SB: store x, failing lock cmpxchg16b (comparand (5,5)) on a third location, load y; P1: store y, mfence, load x"
{
__int128 a; uint32_t x; uint32_t y;
0:rax=5; 0:rdx=5; 0:rbx=6; 0:rcx=6;
}
 P0                  | P1            ;
 movl $1,(x)         | movl $1,(y)   ;
 lock cmpxchg16b (a) | mfence        ;
 movl (y),%esi       | movl (x),%esi ;
exists (0:rsi=0 /\ 1:rsi=0)
EOF
if kit_has cx16; then $KIT_WRAP ./SB+cmpxchg16b-fail+mfence.exe -q $LITMUSOPTS || echo "KIT: SB+cmpxchg16b-fail+mfence.exe exit status $?"; else echo "KIT: SB+cmpxchg16b-fail+mfence.exe skipped: the CPU lacks cx16 (cmpxchg16b)"; fi

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB+cmpxchgs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+cmpxchgs
"SB: lock cmpxchg 0->1 on each own location, then load the other"
{
}
 P0                     | P1                     ;
 movl $0,%eax           | movl $0,%eax           ;
 movl $1,%ebx           | movl $1,%ebx           ;
 lock cmpxchgl %ebx,(x) | lock cmpxchgl %ebx,(y) ;
 movl (y),%ecx          | movl (x),%ecx          ;
exists (0:rcx=0 /\ 1:rcx=0)
EOF
$KIT_WRAP ./SB+cmpxchgs.exe -q $LITMUSOPTS || echo "KIT: SB+cmpxchgs.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB16+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB16+mfences
"SB with 16-byte movdqa and mfence on both sides (fence full)"
{
__int128 a; __int128 b;
0:xmm0=0x10000000000000001; 1:xmm0=0x10000000000000001;
}
 P0               | P1               ;
 movdqa %xmm0,(a) | movdqa %xmm0,(b) ;
 mfence           | mfence           ;
 movdqa (b),%xmm1 | movdqa (a),%xmm1 ;
exists (0:xmm1=0 /\ 1:xmm1=0)
EOF
$KIT_WRAP ./SB16+mfences.exe -q $LITMUSOPTS || echo "KIT: SB16+mfences.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/SB16+movdqas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB16+movdqas
"SB with 16-byte movdqa stores and loads: TSO lets each load pass the earlier store"
{
__int128 a; __int128 b;
0:xmm0=0x10000000000000001; 1:xmm0=0x10000000000000001;
}
 P0               | P1               ;
 movdqa %xmm0,(a) | movdqa %xmm0,(b) ;
 movdqa (b),%xmm1 | movdqa (a),%xmm1 ;
exists (0:xmm1=0 /\ 1:xmm1=0)
EOF
$KIT_WRAP ./SB16+movdqas.exe -q $LITMUSOPTS || echo "KIT: SB16+movdqas.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/Treiber+cmpxchg+mov-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 Treiber+cmpxchg+mov-addr
"Treiber push: mov init, lock cmpxchg link; reader: mov top, address-dependent mov of the node"
{
uint64_t top=d; uint64_t n=0; uint64_t d=2;
0:rax=d; 0:rbx=n; 0:rsi=n;
1:rdi=n;
}
 P0                       | P1               ;
 movq $1,(%rsi)           | movq (top),%rax  ;
 lock cmpxchgq %rbx,(top) | movq (%rax),%rcx ;
exists (1:rax=n /\ 1:rcx=0)
EOF
$KIT_WRAP ./Treiber+cmpxchg+mov-addr.exe -q $LITMUSOPTS || echo "KIT: Treiber+cmpxchg+mov-addr.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/Treiber+cmpxchg+mov-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 Treiber+cmpxchg+mov-po
"Treiber push: mov init, lock cmpxchg link; reader: mov top, independent mov of the node"
{
uint64_t top=d; uint64_t n=0; uint64_t d=2;
0:rax=d; 0:rbx=n; 0:rsi=n;
1:rdi=n;
}
 P0                       | P1               ;
 movq $1,(%rsi)           | movq (top),%rax  ;
 lock cmpxchgq %rbx,(top) | movq (%rdi),%rcx ;
exists (1:rax=n /\ 1:rcx=0)
EOF
$KIT_WRAP ./Treiber+cmpxchg+mov-po.exe -q $LITMUSOPTS || echo "KIT: Treiber+cmpxchg+mov-po.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/x64/TreiberPop+cmpxchg+mov-addr-cmpxchg.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 TreiberPop+cmpxchg+mov-addr-cmpxchg
"Treiber pop vs push: push writes n.next then lock cmpxchg top; pop: mov top, mov top->next, lock cmpxchg top"
{
uint64_t top=d; uint64_t n[2]; uint64_t d[2];
0:rax=d; 0:rbx=n; 0:rsi=n;
}
 P0                       | P1                       ;
 movq %rax,8(%rsi)        | movq (top),%rax          ;
 lock cmpxchgq %rbx,(top) | movq 8(%rax),%rbx        ;
                          | movq %rax,%r8            ;
                          | lock cmpxchgq %rbx,(top) ;
locations [top;]
exists (1:r8=n /\ 1:rbx=0)
EOF
$KIT_WRAP ./TreiberPop+cmpxchg+mov-addr-cmpxchg.exe -q $LITMUSOPTS || echo "KIT: TreiberPop+cmpxchg+mov-addr-cmpxchg.exe exit status $?"
date
