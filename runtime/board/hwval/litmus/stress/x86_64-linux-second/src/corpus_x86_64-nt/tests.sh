#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+lfence+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+lfence+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+lfence+ponant

{
 1:rax=x;
}
 P0          | P1                  ;
 movl $2,(x) | movl $2,(y)         ;
 lfence      | movl $1,%ebx        ;
 movl $1,(y) | movntil %ebx,(%rax) ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+lfence+ponant.t
$KIT_WRAP ./2+2W+lfence+ponant.exe -q $LITMUSOPTS || echo "KIT: 2+2W+lfence+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+lfence+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+lfence+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+lfence+pontna

{
 1:rax=y;
}
 P0          | P1                  ;
 movl $2,(x) | movl $2,%ebx        ;
 lfence      | movntil %ebx,(%rax) ;
 movl $1,(y) | movl $1,(x)         ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+lfence+pontna.t
$KIT_WRAP ./2+2W+lfence+pontna.exe -q $LITMUSOPTS || echo "KIT: 2+2W+lfence+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+mfence+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+mfence+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+mfence+ponant

{
 1:rax=x;
}
 P0          | P1                  ;
 movl $2,(x) | movl $2,(y)         ;
 mfence      | movl $1,%ebx        ;
 movl $1,(y) | movntil %ebx,(%rax) ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+mfence+ponant.t
$KIT_WRAP ./2+2W+mfence+ponant.exe -q $LITMUSOPTS || echo "KIT: 2+2W+mfence+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+mfence+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+mfence+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+mfence+pontna

{
 1:rax=y;
}
 P0          | P1                  ;
 movl $2,(x) | movl $2,%ebx        ;
 mfence      | movntil %ebx,(%rax) ;
 movl $1,(y) | movl $1,(x)         ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+mfence+pontna.t
$KIT_WRAP ./2+2W+mfence+pontna.exe -q $LITMUSOPTS || echo "KIT: 2+2W+mfence+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+po+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+po+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+po+ponant

{
 1:rax=x;
}
 P0          | P1                  ;
 movl $2,(x) | movl $2,(y)         ;
 movl $1,(y) | movl $1,%ebx        ;
             | movntil %ebx,(%rax) ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+po+ponant.t
$KIT_WRAP ./2+2W+po+ponant.exe -q $LITMUSOPTS || echo "KIT: 2+2W+po+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+po+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+po+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+po+pontna

{
 1:rax=y;
}
 P0          | P1                  ;
 movl $2,(x) | movl $2,%ebx        ;
 movl $1,(y) | movntil %ebx,(%rax) ;
             | movl $1,(x)         ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+po+pontna.t
$KIT_WRAP ./2+2W+po+pontna.exe -q $LITMUSOPTS || echo "KIT: 2+2W+po+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+poaa+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+poaa+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+poaa+pontna

{
 1:rax=y;
}
 P0             | P1                  ;
 movl $2,%eax   | movl $2,%ebx        ;
 xchgl (x),%eax | movntil %ebx,(%rax) ;
 movl $1,%ebx   | movl $1,(x)         ;
 xchgl (y),%ebx |                     ;

exists ([x]=2 /\ [y]=2 /\ 0:rax=1 /\ 0:rbx=0)
Generated assembler
EOF
cat 2+2W+poaa+pontna.t
$KIT_WRAP ./2+2W+poaa+pontna.exe -q $LITMUSOPTS || echo "KIT: 2+2W+poaa+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+poana+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+poana+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+poana+pontna

{
 1:rax=y;
}
 P0             | P1                  ;
 movl $2,%eax   | movl $2,%ebx        ;
 xchgl (x),%eax | movntil %ebx,(%rax) ;
 movl $1,(y)    | movl $1,(x)         ;

exists ([x]=2 /\ [y]=2 /\ 0:rax=1)
Generated assembler
EOF
cat 2+2W+poana+pontna.t
$KIT_WRAP ./2+2W+poana+pontna.exe -q $LITMUSOPTS || echo "KIT: 2+2W+poana+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ponaa+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+ponaa+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+ponaa+ponant

{
 1:rax=x;
}
 P0             | P1                  ;
 movl $2,(x)    | movl $2,(y)         ;
 movl $1,%eax   | movl $1,%ebx        ;
 xchgl (y),%eax | movntil %ebx,(%rax) ;

exists ([x]=2 /\ [y]=2 /\ 0:rax=0)
Generated assembler
EOF
cat 2+2W+ponaa+ponant.t
$KIT_WRAP ./2+2W+ponaa+ponant.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ponaa+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ponaa+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+ponaa+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+ponaa+pontna

{
 1:rax=y;
}
 P0             | P1                  ;
 movl $2,(x)    | movl $2,%ebx        ;
 movl $1,%eax   | movntil %ebx,(%rax) ;
 xchgl (y),%eax | movl $1,(x)         ;

exists ([x]=2 /\ [y]=2 /\ 0:rax=0)
Generated assembler
EOF
cat 2+2W+ponaa+pontna.t
$KIT_WRAP ./2+2W+ponaa+pontna.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ponaa+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ponant+poaa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+ponant+poaa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+ponant+poaa

{
 0:rax=y;
}
 P0                  | P1             ;
 movl $2,(x)         | movl $2,%ebx   ;
 movl $1,%ebx        | xchgl (y),%ebx ;
 movntil %ebx,(%rax) | movl $1,%ecx   ;
                     | xchgl (x),%ecx ;

exists ([x]=2 /\ [y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat 2+2W+ponant+poaa.t
$KIT_WRAP ./2+2W+ponant+poaa.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ponant+poaa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ponant+poana.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+ponant+poana.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+ponant+poana

{
 0:rax=y;
}
 P0                  | P1             ;
 movl $2,(x)         | movl $2,%ebx   ;
 movl $1,%ebx        | xchgl (y),%ebx ;
 movntil %ebx,(%rax) | movl $1,(x)    ;

exists ([x]=2 /\ [y]=2 /\ 1:rbx=1)
Generated assembler
EOF
cat 2+2W+ponant+poana.t
$KIT_WRAP ./2+2W+ponant+poana.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ponant+poana.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ponant+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+ponant+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+ponant+pontna

{
 0:rax=y;
 1:rax=y;
}
 P0                  | P1                  ;
 movl $2,(x)         | movl $2,%ebx        ;
 movl $1,%ebx        | movntil %ebx,(%rax) ;
 movntil %ebx,(%rax) | movl $1,(x)         ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ponant+pontna.t
$KIT_WRAP ./2+2W+ponant+pontna.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ponant+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+ponants.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+ponants.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+ponants

{
 0:rax=y;
 1:rbx=x;
}
 P0                  | P1                  ;
 movl $2,(x)         | movl $2,(y)         ;
 movl $1,%ebx        | movl $1,%ecx        ;
 movntil %ebx,(%rax) | movntil %ecx,(%rbx) ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+ponants.t
$KIT_WRAP ./2+2W+ponants.exe -q $LITMUSOPTS || echo "KIT: 2+2W+ponants.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+pontnas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+pontnas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+pontnas

{
 0:rax=x;
 1:rbx=y;
}
 P0                  | P1                  ;
 movl $2,%ebx        | movl $2,%ecx        ;
 movntil %ebx,(%rax) | movntil %ecx,(%rbx) ;
 movl $1,(y)         | movl $1,(x)         ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+pontnas.t
$KIT_WRAP ./2+2W+pontnas.exe -q $LITMUSOPTS || echo "KIT: 2+2W+pontnas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+sfence+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+sfence+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+sfence+ponant

{
 1:rax=x;
}
 P0          | P1                  ;
 movl $2,(x) | movl $2,(y)         ;
 sfence      | movl $1,%ebx        ;
 movl $1,(y) | movntil %ebx,(%rax) ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+sfence+ponant.t
$KIT_WRAP ./2+2W+sfence+ponant.exe -q $LITMUSOPTS || echo "KIT: 2+2W+sfence+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+sfence+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/2+2W+sfence+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+sfence+pontna

{
 1:rax=y;
}
 P0          | P1                  ;
 movl $2,(x) | movl $2,%ebx        ;
 sfence      | movntil %ebx,(%rax) ;
 movl $1,(y) | movl $1,(x)         ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+sfence+pontna.t
$KIT_WRAP ./2+2W+sfence+pontna.exe -q $LITMUSOPTS || echo "KIT: 2+2W+sfence+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+lfence+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/LB+lfence+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+lfence+ponant

{
 1:rbx=x;
}
 P0            | P1                  ;
 movl (x),%eax | movl (y),%eax       ;
 lfence        | movl $1,%ecx        ;
 movl $1,(y)   | movntil %ecx,(%rbx) ;

exists (0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat LB+lfence+ponant.t
$KIT_WRAP ./LB+lfence+ponant.exe -q $LITMUSOPTS || echo "KIT: LB+lfence+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+mfence+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/LB+mfence+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+mfence+ponant

{
 1:rbx=x;
}
 P0            | P1                  ;
 movl (x),%eax | movl (y),%eax       ;
 mfence        | movl $1,%ecx        ;
 movl $1,(y)   | movntil %ecx,(%rbx) ;

exists (0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat LB+mfence+ponant.t
$KIT_WRAP ./LB+mfence+ponant.exe -q $LITMUSOPTS || echo "KIT: LB+mfence+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+po+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/LB+po+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+po+ponant

{
 1:rbx=x;
}
 P0            | P1                  ;
 movl (x),%eax | movl (y),%eax       ;
 movl $1,(y)   | movl $1,%ecx        ;
               | movntil %ecx,(%rbx) ;

exists (0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat LB+po+ponant.t
$KIT_WRAP ./LB+po+ponant.exe -q $LITMUSOPTS || echo "KIT: LB+po+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ponaa+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/LB+ponaa+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+ponaa+ponant

{
 1:rbx=x;
}
 P0             | P1                  ;
 movl (x),%eax  | movl (y),%eax       ;
 movl $1,%ebx   | movl $1,%ecx        ;
 xchgl (y),%ebx | movntil %ecx,(%rbx) ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rax=1)
Generated assembler
EOF
cat LB+ponaa+ponant.t
$KIT_WRAP ./LB+ponaa+ponant.exe -q $LITMUSOPTS || echo "KIT: LB+ponaa+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ponants.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/LB+ponants.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+ponants

{
 0:rbx=y;
 1:rcx=x;
}
 P0                  | P1                  ;
 movl (x),%eax       | movl (y),%eax       ;
 movl $1,%ecx        | movl $1,%edx        ;
 movntil %ecx,(%rbx) | movntil %edx,(%rcx) ;

exists (0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat LB+ponants.t
$KIT_WRAP ./LB+ponants.exe -q $LITMUSOPTS || echo "KIT: LB+ponants.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+sfence+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/LB+sfence+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+sfence+ponant

{
 1:rbx=x;
}
 P0            | P1                  ;
 movl (x),%eax | movl (y),%eax       ;
 sfence        | movl $1,%ecx        ;
 movl $1,(y)   | movntil %ecx,(%rbx) ;

exists (0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat LB+sfence+ponant.t
$KIT_WRAP ./LB+sfence+ponant.exe -q $LITMUSOPTS || echo "KIT: LB+sfence+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+ponant+lfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP+ponant+lfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+ponant+lfence

{
 0:rax=y;
}
 P0                  | P1            ;
 movl $1,(x)         | movl (y),%ebx ;
 movl $1,%ebx        | lfence        ;
 movntil %ebx,(%rax) | movl (x),%ecx ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+ponant+lfence.t
$KIT_WRAP ./MP+ponant+lfence.exe -q $LITMUSOPTS || echo "KIT: MP+ponant+lfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+ponant+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP+ponant+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+ponant+mfence

{
 0:rax=y;
}
 P0                  | P1            ;
 movl $1,(x)         | movl (y),%ebx ;
 movl $1,%ebx        | mfence        ;
 movntil %ebx,(%rax) | movl (x),%ecx ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+ponant+mfence.t
$KIT_WRAP ./MP+ponant+mfence.exe -q $LITMUSOPTS || echo "KIT: MP+ponant+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+ponant+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP+ponant+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+ponant+po

{
 0:rax=y;
}
 P0                  | P1            ;
 movl $1,(x)         | movl (y),%ebx ;
 movl $1,%ebx        | movl (x),%ecx ;
 movntil %ebx,(%rax) |               ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+ponant+po.t
$KIT_WRAP ./MP+ponant+po.exe -q $LITMUSOPTS || echo "KIT: MP+ponant+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+ponant+sfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP+ponant+sfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+ponant+sfence

{
 0:rax=y;
}
 P0                  | P1            ;
 movl $1,(x)         | movl (y),%ebx ;
 movl $1,%ebx        | sfence        ;
 movntil %ebx,(%rax) | movl (x),%ecx ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+ponant+sfence.t
$KIT_WRAP ./MP+ponant+sfence.exe -q $LITMUSOPTS || echo "KIT: MP+ponant+sfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pontna+lfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP+pontna+lfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+pontna+lfence

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | lfence        ;
 movl $1,(y)         | movl (x),%ecx ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+pontna+lfence.t
$KIT_WRAP ./MP+pontna+lfence.exe -q $LITMUSOPTS || echo "KIT: MP+pontna+lfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pontna+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP+pontna+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+pontna+mfence

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | mfence        ;
 movl $1,(y)         | movl (x),%ecx ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+pontna+mfence.t
$KIT_WRAP ./MP+pontna+mfence.exe -q $LITMUSOPTS || echo "KIT: MP+pontna+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pontna+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP+pontna+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+pontna+po

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | movl (x),%ecx ;
 movl $1,(y)         |               ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+pontna+po.t
$KIT_WRAP ./MP+pontna+po.exe -q $LITMUSOPTS || echo "KIT: MP+pontna+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pontna+sfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP+pontna+sfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+pontna+sfence

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | sfence        ;
 movl $1,(y)         | movl (x),%ecx ;

exists (1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP+pontna+sfence.t
$KIT_WRAP ./MP+pontna+sfence.exe -q $LITMUSOPTS || echo "KIT: MP+pontna+sfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP-xchg+ponant+rmw-lfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP-xchg+ponant+rmw-lfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP-xchg+ponant+rmw-lfence

{
 0:rax=y;
}
 P0                  | P1             ;
 movl $1,(x)         | movl $2,%ebx   ;
 movl $1,%ebx        | xchgl (y),%ebx ;
 movntil %ebx,(%rax) | lfence         ;
                     | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP-xchg+ponant+rmw-lfence.t
$KIT_WRAP ./MP-xchg+ponant+rmw-lfence.exe -q $LITMUSOPTS || echo "KIT: MP-xchg+ponant+rmw-lfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP-xchg+ponant+rmw-mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP-xchg+ponant+rmw-mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP-xchg+ponant+rmw-mfence

{
 0:rax=y;
}
 P0                  | P1             ;
 movl $1,(x)         | movl $2,%ebx   ;
 movl $1,%ebx        | xchgl (y),%ebx ;
 movntil %ebx,(%rax) | mfence         ;
                     | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP-xchg+ponant+rmw-mfence.t
$KIT_WRAP ./MP-xchg+ponant+rmw-mfence.exe -q $LITMUSOPTS || echo "KIT: MP-xchg+ponant+rmw-mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP-xchg+ponant+rmw-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP-xchg+ponant+rmw-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP-xchg+ponant+rmw-po

{
 0:rax=y;
}
 P0                  | P1             ;
 movl $1,(x)         | movl $2,%ebx   ;
 movl $1,%ebx        | xchgl (y),%ebx ;
 movntil %ebx,(%rax) | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP-xchg+ponant+rmw-po.t
$KIT_WRAP ./MP-xchg+ponant+rmw-po.exe -q $LITMUSOPTS || echo "KIT: MP-xchg+ponant+rmw-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP-xchg+ponant+rmw-sfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP-xchg+ponant+rmw-sfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP-xchg+ponant+rmw-sfence

{
 0:rax=y;
}
 P0                  | P1             ;
 movl $1,(x)         | movl $2,%ebx   ;
 movl $1,%ebx        | xchgl (y),%ebx ;
 movntil %ebx,(%rax) | sfence         ;
                     | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP-xchg+ponant+rmw-sfence.t
$KIT_WRAP ./MP-xchg+ponant+rmw-sfence.exe -q $LITMUSOPTS || echo "KIT: MP-xchg+ponant+rmw-sfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP-xchg+ponant+rmwnaa-poana.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP-xchg+ponant+rmwnaa-poana.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP-xchg+ponant+rmwnaa-poana

{
 0:rax=y;
}
 P0                  | P1             ;
 movl $1,(x)         | movl $2,%ebx   ;
 movl $1,%ebx        | xchgl (y),%ebx ;
 movntil %ebx,(%rax) | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP-xchg+ponant+rmwnaa-poana.t
$KIT_WRAP ./MP-xchg+ponant+rmwnaa-poana.exe -q $LITMUSOPTS || echo "KIT: MP-xchg+ponant+rmwnaa-poana.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP-xchg+ponant+rmwnant-pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP-xchg+ponant+rmwnant-pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP-xchg+ponant+rmwnant-pontna

{
 0:rax=y;
}
 P0                  | P1             ;
 movl $1,(x)         | movl $2,%ebx   ;
 movl $1,%ebx        | xchgl (y),%ebx ;
 movntil %ebx,(%rax) | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP-xchg+ponant+rmwnant-pontna.t
$KIT_WRAP ./MP-xchg+ponant+rmwnant-pontna.exe -q $LITMUSOPTS || echo "KIT: MP-xchg+ponant+rmwnant-pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP-xchg+pontna+rmw-lfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP-xchg+pontna+rmw-lfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP-xchg+pontna+rmw-lfence

{
 0:rax=x;
}
 P0                  | P1             ;
 movl $1,%ebx        | movl $2,%ebx   ;
 movntil %ebx,(%rax) | xchgl (y),%ebx ;
 movl $1,(y)         | lfence         ;
                     | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP-xchg+pontna+rmw-lfence.t
$KIT_WRAP ./MP-xchg+pontna+rmw-lfence.exe -q $LITMUSOPTS || echo "KIT: MP-xchg+pontna+rmw-lfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP-xchg+pontna+rmw-mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP-xchg+pontna+rmw-mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP-xchg+pontna+rmw-mfence

{
 0:rax=x;
}
 P0                  | P1             ;
 movl $1,%ebx        | movl $2,%ebx   ;
 movntil %ebx,(%rax) | xchgl (y),%ebx ;
 movl $1,(y)         | mfence         ;
                     | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP-xchg+pontna+rmw-mfence.t
$KIT_WRAP ./MP-xchg+pontna+rmw-mfence.exe -q $LITMUSOPTS || echo "KIT: MP-xchg+pontna+rmw-mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP-xchg+pontna+rmw-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP-xchg+pontna+rmw-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP-xchg+pontna+rmw-po

{
 0:rax=x;
}
 P0                  | P1             ;
 movl $1,%ebx        | movl $2,%ebx   ;
 movntil %ebx,(%rax) | xchgl (y),%ebx ;
 movl $1,(y)         | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP-xchg+pontna+rmw-po.t
$KIT_WRAP ./MP-xchg+pontna+rmw-po.exe -q $LITMUSOPTS || echo "KIT: MP-xchg+pontna+rmw-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP-xchg+pontna+rmw-sfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP-xchg+pontna+rmw-sfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP-xchg+pontna+rmw-sfence

{
 0:rax=x;
}
 P0                  | P1             ;
 movl $1,%ebx        | movl $2,%ebx   ;
 movntil %ebx,(%rax) | xchgl (y),%ebx ;
 movl $1,(y)         | sfence         ;
                     | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP-xchg+pontna+rmw-sfence.t
$KIT_WRAP ./MP-xchg+pontna+rmw-sfence.exe -q $LITMUSOPTS || echo "KIT: MP-xchg+pontna+rmw-sfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP-xchg+pontna+rmwnaa-poana.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP-xchg+pontna+rmwnaa-poana.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP-xchg+pontna+rmwnaa-poana

{
 0:rax=x;
}
 P0                  | P1             ;
 movl $1,%ebx        | movl $2,%ebx   ;
 movntil %ebx,(%rax) | xchgl (y),%ebx ;
 movl $1,(y)         | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP-xchg+pontna+rmwnaa-poana.t
$KIT_WRAP ./MP-xchg+pontna+rmwnaa-poana.exe -q $LITMUSOPTS || echo "KIT: MP-xchg+pontna+rmwnaa-poana.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP-xchg+pontna+rmwnant-pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/MP-xchg+pontna+rmwnant-pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP-xchg+pontna+rmwnant-pontna

{
 0:rax=x;
}
 P0                  | P1             ;
 movl $1,%ebx        | movl $2,%ebx   ;
 movntil %ebx,(%rax) | xchgl (y),%ebx ;
 movl $1,(y)         | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat MP-xchg+pontna+rmwnant-pontna.t
$KIT_WRAP ./MP-xchg+pontna+rmwnant-pontna.exe -q $LITMUSOPTS || echo "KIT: MP-xchg+pontna+rmwnant-pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+lfence+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+lfence+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+lfence+pontna

{
 1:rax=y;
}
 P0          | P1                  ;
 movl $1,(x) | movl $2,%ebx        ;
 lfence      | movntil %ebx,(%rax) ;
 movl $1,(y) | movl (x),%ecx       ;

exists ([y]=2 /\ 1:rcx=0)
Generated assembler
EOF
cat R+lfence+pontna.t
$KIT_WRAP ./R+lfence+pontna.exe -q $LITMUSOPTS || echo "KIT: R+lfence+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+mfence+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+mfence+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+mfence+pontna

{
 1:rax=y;
}
 P0          | P1                  ;
 movl $1,(x) | movl $2,%ebx        ;
 mfence      | movntil %ebx,(%rax) ;
 movl $1,(y) | movl (x),%ecx       ;

exists ([y]=2 /\ 1:rcx=0)
Generated assembler
EOF
cat R+mfence+pontna.t
$KIT_WRAP ./R+mfence+pontna.exe -q $LITMUSOPTS || echo "KIT: R+mfence+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+po+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+po+pontna

{
 1:rax=y;
}
 P0          | P1                  ;
 movl $1,(x) | movl $2,%ebx        ;
 movl $1,(y) | movntil %ebx,(%rax) ;
             | movl (x),%ecx       ;

exists ([y]=2 /\ 1:rcx=0)
Generated assembler
EOF
cat R+po+pontna.t
$KIT_WRAP ./R+po+pontna.exe -q $LITMUSOPTS || echo "KIT: R+po+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+poaa+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+poaa+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+poaa+pontna

{
 1:rax=y;
}
 P0             | P1                  ;
 movl $1,%eax   | movl $2,%ebx        ;
 xchgl (x),%eax | movntil %ebx,(%rax) ;
 movl $1,%ebx   | movl (x),%ecx       ;
 xchgl (y),%ebx |                     ;

exists ([y]=2 /\ 0:rax=0 /\ 0:rbx=0 /\ 1:rcx=0)
Generated assembler
EOF
cat R+poaa+pontna.t
$KIT_WRAP ./R+poaa+pontna.exe -q $LITMUSOPTS || echo "KIT: R+poaa+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+poana+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+poana+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+poana+pontna

{
 1:rax=y;
}
 P0             | P1                  ;
 movl $1,%eax   | movl $2,%ebx        ;
 xchgl (x),%eax | movntil %ebx,(%rax) ;
 movl $1,(y)    | movl (x),%ecx       ;

exists ([y]=2 /\ 0:rax=0 /\ 1:rcx=0)
Generated assembler
EOF
cat R+poana+pontna.t
$KIT_WRAP ./R+poana+pontna.exe -q $LITMUSOPTS || echo "KIT: R+poana+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+ponaa+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+ponaa+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+ponaa+pontna

{
 1:rax=y;
}
 P0             | P1                  ;
 movl $1,(x)    | movl $2,%ebx        ;
 movl $1,%eax   | movntil %ebx,(%rax) ;
 xchgl (y),%eax | movl (x),%ecx       ;

exists ([y]=2 /\ 0:rax=0 /\ 1:rcx=0)
Generated assembler
EOF
cat R+ponaa+pontna.t
$KIT_WRAP ./R+ponaa+pontna.exe -q $LITMUSOPTS || echo "KIT: R+ponaa+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+ponant+lfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+ponant+lfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+ponant+lfence

{
 0:rax=y;
}
 P0                  | P1            ;
 movl $1,(x)         | movl $2,(y)   ;
 movl $1,%ebx        | lfence        ;
 movntil %ebx,(%rax) | movl (x),%ebx ;

exists ([y]=2 /\ 1:rbx=0)
Generated assembler
EOF
cat R+ponant+lfence.t
$KIT_WRAP ./R+ponant+lfence.exe -q $LITMUSOPTS || echo "KIT: R+ponant+lfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+ponant+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+ponant+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+ponant+mfence

{
 0:rax=y;
}
 P0                  | P1            ;
 movl $1,(x)         | movl $2,(y)   ;
 movl $1,%ebx        | mfence        ;
 movntil %ebx,(%rax) | movl (x),%ebx ;

exists ([y]=2 /\ 1:rbx=0)
Generated assembler
EOF
cat R+ponant+mfence.t
$KIT_WRAP ./R+ponant+mfence.exe -q $LITMUSOPTS || echo "KIT: R+ponant+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+ponant+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+ponant+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+ponant+po

{
 0:rax=y;
}
 P0                  | P1            ;
 movl $1,(x)         | movl $2,(y)   ;
 movl $1,%ebx        | movl (x),%ebx ;
 movntil %ebx,(%rax) |               ;

exists ([y]=2 /\ 1:rbx=0)
Generated assembler
EOF
cat R+ponant+po.t
$KIT_WRAP ./R+ponant+po.exe -q $LITMUSOPTS || echo "KIT: R+ponant+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+ponant+poana.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+ponant+poana.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+ponant+poana

{
 0:rax=y;
}
 P0                  | P1             ;
 movl $1,(x)         | movl $2,%ebx   ;
 movl $1,%ebx        | xchgl (y),%ebx ;
 movntil %ebx,(%rax) | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat R+ponant+poana.t
$KIT_WRAP ./R+ponant+poana.exe -q $LITMUSOPTS || echo "KIT: R+ponant+poana.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+ponant+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+ponant+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+ponant+pontna

{
 0:rax=y;
 1:rax=y;
}
 P0                  | P1                  ;
 movl $1,(x)         | movl $2,%ebx        ;
 movl $1,%ebx        | movntil %ebx,(%rax) ;
 movntil %ebx,(%rax) | movl (x),%ecx       ;

exists ([y]=2 /\ 1:rcx=0)
Generated assembler
EOF
cat R+ponant+pontna.t
$KIT_WRAP ./R+ponant+pontna.exe -q $LITMUSOPTS || echo "KIT: R+ponant+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+ponant+sfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+ponant+sfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+ponant+sfence

{
 0:rax=y;
}
 P0                  | P1            ;
 movl $1,(x)         | movl $2,(y)   ;
 movl $1,%ebx        | sfence        ;
 movntil %ebx,(%rax) | movl (x),%ebx ;

exists ([y]=2 /\ 1:rbx=0)
Generated assembler
EOF
cat R+ponant+sfence.t
$KIT_WRAP ./R+ponant+sfence.exe -q $LITMUSOPTS || echo "KIT: R+ponant+sfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+pontna+lfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+pontna+lfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+pontna+lfence

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl $2,(y)   ;
 movntil %ebx,(%rax) | lfence        ;
 movl $1,(y)         | movl (x),%ebx ;

exists ([y]=2 /\ 1:rbx=0)
Generated assembler
EOF
cat R+pontna+lfence.t
$KIT_WRAP ./R+pontna+lfence.exe -q $LITMUSOPTS || echo "KIT: R+pontna+lfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+pontna+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+pontna+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+pontna+mfence

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl $2,(y)   ;
 movntil %ebx,(%rax) | mfence        ;
 movl $1,(y)         | movl (x),%ebx ;

exists ([y]=2 /\ 1:rbx=0)
Generated assembler
EOF
cat R+pontna+mfence.t
$KIT_WRAP ./R+pontna+mfence.exe -q $LITMUSOPTS || echo "KIT: R+pontna+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+pontna+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+pontna+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+pontna+po

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl $2,(y)   ;
 movntil %ebx,(%rax) | movl (x),%ebx ;
 movl $1,(y)         |               ;

exists ([y]=2 /\ 1:rbx=0)
Generated assembler
EOF
cat R+pontna+po.t
$KIT_WRAP ./R+pontna+po.exe -q $LITMUSOPTS || echo "KIT: R+pontna+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+pontna+poana.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+pontna+poana.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+pontna+poana

{
 0:rax=x;
}
 P0                  | P1             ;
 movl $1,%ebx        | movl $2,%ebx   ;
 movntil %ebx,(%rax) | xchgl (y),%ebx ;
 movl $1,(y)         | movl (x),%ecx  ;

exists ([y]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat R+pontna+poana.t
$KIT_WRAP ./R+pontna+poana.exe -q $LITMUSOPTS || echo "KIT: R+pontna+poana.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+pontna+sfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+pontna+sfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+pontna+sfence

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $1,%ebx        | movl $2,(y)   ;
 movntil %ebx,(%rax) | sfence        ;
 movl $1,(y)         | movl (x),%ebx ;

exists ([y]=2 /\ 1:rbx=0)
Generated assembler
EOF
cat R+pontna+sfence.t
$KIT_WRAP ./R+pontna+sfence.exe -q $LITMUSOPTS || echo "KIT: R+pontna+sfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+pontnas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+pontnas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+pontnas

{
 0:rax=x;
 1:rbx=y;
}
 P0                  | P1                  ;
 movl $1,%ebx        | movl $2,%ecx        ;
 movntil %ebx,(%rax) | movntil %ecx,(%rbx) ;
 movl $1,(y)         | movl (x),%edx       ;

exists ([y]=2 /\ 1:rdx=0)
Generated assembler
EOF
cat R+pontnas.t
$KIT_WRAP ./R+pontnas.exe -q $LITMUSOPTS || echo "KIT: R+pontnas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+sfence+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/R+sfence+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+sfence+pontna

{
 1:rax=y;
}
 P0          | P1                  ;
 movl $1,(x) | movl $2,%ebx        ;
 sfence      | movntil %ebx,(%rax) ;
 movl $1,(y) | movl (x),%ecx       ;

exists ([y]=2 /\ 1:rcx=0)
Generated assembler
EOF
cat R+sfence+pontna.t
$KIT_WRAP ./R+sfence+pontna.exe -q $LITMUSOPTS || echo "KIT: R+sfence+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+lfence+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/RWC+lfence+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 RWC+lfence+pontna

{
 1:rax=y;
}
 P0            | P1                  | P2          ;
 movl (x),%eax | movl $1,%ebx        | movl $1,(x) ;
 lfence        | movntil %ebx,(%rax) |             ;
 movl (y),%ebx | movl (x),%ecx       |             ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rcx=0)
Generated assembler
EOF
cat RWC+lfence+pontna.t
$KIT_WRAP ./RWC+lfence+pontna.exe -q $LITMUSOPTS || echo "KIT: RWC+lfence+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+mfence+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/RWC+mfence+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 RWC+mfence+pontna

{
 1:rax=y;
}
 P0            | P1                  | P2          ;
 movl (x),%eax | movl $1,%ebx        | movl $1,(x) ;
 mfence        | movntil %ebx,(%rax) |             ;
 movl (y),%ebx | movl (x),%ecx       |             ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rcx=0)
Generated assembler
EOF
cat RWC+mfence+pontna.t
$KIT_WRAP ./RWC+mfence+pontna.exe -q $LITMUSOPTS || echo "KIT: RWC+mfence+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+po+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/RWC+po+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 RWC+po+pontna

{
 1:rax=y;
}
 P0            | P1                  | P2          ;
 movl (x),%eax | movl $1,%ebx        | movl $1,(x) ;
 movl (y),%ebx | movntil %ebx,(%rax) |             ;
               | movl (x),%ecx       |             ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rcx=0)
Generated assembler
EOF
cat RWC+po+pontna.t
$KIT_WRAP ./RWC+po+pontna.exe -q $LITMUSOPTS || echo "KIT: RWC+po+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+sfence+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/RWC+sfence+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 RWC+sfence+pontna

{
 1:rax=y;
}
 P0            | P1                  | P2          ;
 movl (x),%eax | movl $1,%ebx        | movl $1,(x) ;
 sfence        | movntil %ebx,(%rax) |             ;
 movl (y),%ebx | movl (x),%ecx       |             ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rcx=0)
Generated assembler
EOF
cat RWC+sfence+pontna.t
$KIT_WRAP ./RWC+sfence+pontna.exe -q $LITMUSOPTS || echo "KIT: RWC+sfence+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+lfence+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+lfence+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+lfence+ponant

{
 1:rbx=x;
}
 P0          | P1                  ;
 movl $2,(x) | movl (y),%eax       ;
 lfence      | movl $1,%ecx        ;
 movl $1,(y) | movntil %ecx,(%rbx) ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+lfence+ponant.t
$KIT_WRAP ./S+lfence+ponant.exe -q $LITMUSOPTS || echo "KIT: S+lfence+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+mfence+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+mfence+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+mfence+ponant

{
 1:rbx=x;
}
 P0          | P1                  ;
 movl $2,(x) | movl (y),%eax       ;
 mfence      | movl $1,%ecx        ;
 movl $1,(y) | movntil %ecx,(%rbx) ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+mfence+ponant.t
$KIT_WRAP ./S+mfence+ponant.exe -q $LITMUSOPTS || echo "KIT: S+mfence+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+po+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+po+ponant

{
 1:rbx=x;
}
 P0          | P1                  ;
 movl $2,(x) | movl (y),%eax       ;
 movl $1,(y) | movl $1,%ecx        ;
             | movntil %ecx,(%rbx) ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+po+ponant.t
$KIT_WRAP ./S+po+ponant.exe -q $LITMUSOPTS || echo "KIT: S+po+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+poaa+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+poaa+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+poaa+ponant

{
 1:rbx=x;
}
 P0             | P1                  ;
 movl $2,%eax   | movl (y),%eax       ;
 xchgl (x),%eax | movl $1,%ecx        ;
 movl $1,%ebx   | movntil %ecx,(%rbx) ;
 xchgl (y),%ebx |                     ;

exists ([x]=2 /\ 0:rax=1 /\ 0:rbx=0 /\ 1:rax=1)
Generated assembler
EOF
cat S+poaa+ponant.t
$KIT_WRAP ./S+poaa+ponant.exe -q $LITMUSOPTS || echo "KIT: S+poaa+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+poana+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+poana+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+poana+ponant

{
 1:rbx=x;
}
 P0             | P1                  ;
 movl $2,%eax   | movl (y),%eax       ;
 xchgl (x),%eax | movl $1,%ecx        ;
 movl $1,(y)    | movntil %ecx,(%rbx) ;

exists ([x]=2 /\ 0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat S+poana+ponant.t
$KIT_WRAP ./S+poana+ponant.exe -q $LITMUSOPTS || echo "KIT: S+poana+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+ponaa+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+ponaa+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+ponaa+ponant

{
 1:rbx=x;
}
 P0             | P1                  ;
 movl $2,(x)    | movl (y),%eax       ;
 movl $1,%eax   | movl $1,%ecx        ;
 xchgl (y),%eax | movntil %ecx,(%rbx) ;

exists ([x]=2 /\ 0:rax=0 /\ 1:rax=1)
Generated assembler
EOF
cat S+ponaa+ponant.t
$KIT_WRAP ./S+ponaa+ponant.exe -q $LITMUSOPTS || echo "KIT: S+ponaa+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+ponant+lfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+ponant+lfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+ponant+lfence

{
 0:rax=y;
}
 P0                  | P1            ;
 movl $2,(x)         | movl (y),%ebx ;
 movl $1,%ebx        | lfence        ;
 movntil %ebx,(%rax) | movl $1,(x)   ;

exists ([x]=2 /\ 1:rbx=1)
Generated assembler
EOF
cat S+ponant+lfence.t
$KIT_WRAP ./S+ponant+lfence.exe -q $LITMUSOPTS || echo "KIT: S+ponant+lfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+ponant+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+ponant+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+ponant+mfence

{
 0:rax=y;
}
 P0                  | P1            ;
 movl $2,(x)         | movl (y),%ebx ;
 movl $1,%ebx        | mfence        ;
 movntil %ebx,(%rax) | movl $1,(x)   ;

exists ([x]=2 /\ 1:rbx=1)
Generated assembler
EOF
cat S+ponant+mfence.t
$KIT_WRAP ./S+ponant+mfence.exe -q $LITMUSOPTS || echo "KIT: S+ponant+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+ponant+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+ponant+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+ponant+po

{
 0:rax=y;
}
 P0                  | P1            ;
 movl $2,(x)         | movl (y),%ebx ;
 movl $1,%ebx        | movl $1,(x)   ;
 movntil %ebx,(%rax) |               ;

exists ([x]=2 /\ 1:rbx=1)
Generated assembler
EOF
cat S+ponant+po.t
$KIT_WRAP ./S+ponant+po.exe -q $LITMUSOPTS || echo "KIT: S+ponant+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+ponant+ponaa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+ponant+ponaa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+ponant+ponaa

{
 0:rax=y;
}
 P0                  | P1             ;
 movl $2,(x)         | movl (y),%ebx  ;
 movl $1,%ebx        | movl $1,%ecx   ;
 movntil %ebx,(%rax) | xchgl (x),%ecx ;

exists ([x]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat S+ponant+ponaa.t
$KIT_WRAP ./S+ponant+ponaa.exe -q $LITMUSOPTS || echo "KIT: S+ponant+ponaa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+ponant+sfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+ponant+sfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+ponant+sfence

{
 0:rax=y;
}
 P0                  | P1            ;
 movl $2,(x)         | movl (y),%ebx ;
 movl $1,%ebx        | sfence        ;
 movntil %ebx,(%rax) | movl $1,(x)   ;

exists ([x]=2 /\ 1:rbx=1)
Generated assembler
EOF
cat S+ponant+sfence.t
$KIT_WRAP ./S+ponant+sfence.exe -q $LITMUSOPTS || echo "KIT: S+ponant+sfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+ponants.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+ponants.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+ponants

{
 0:rax=y;
 1:rcx=x;
}
 P0                  | P1                  ;
 movl $2,(x)         | movl (y),%ebx       ;
 movl $1,%ebx        | movl $1,%edx        ;
 movntil %ebx,(%rax) | movntil %edx,(%rcx) ;

exists ([x]=2 /\ 1:rbx=1)
Generated assembler
EOF
cat S+ponants.t
$KIT_WRAP ./S+ponants.exe -q $LITMUSOPTS || echo "KIT: S+ponants.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+pontna+lfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+pontna+lfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+pontna+lfence

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $2,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | lfence        ;
 movl $1,(y)         | movl $1,(x)   ;

exists ([x]=2 /\ 1:rbx=1)
Generated assembler
EOF
cat S+pontna+lfence.t
$KIT_WRAP ./S+pontna+lfence.exe -q $LITMUSOPTS || echo "KIT: S+pontna+lfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+pontna+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+pontna+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+pontna+mfence

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $2,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | mfence        ;
 movl $1,(y)         | movl $1,(x)   ;

exists ([x]=2 /\ 1:rbx=1)
Generated assembler
EOF
cat S+pontna+mfence.t
$KIT_WRAP ./S+pontna+mfence.exe -q $LITMUSOPTS || echo "KIT: S+pontna+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+pontna+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+pontna+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+pontna+po

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $2,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | movl $1,(x)   ;
 movl $1,(y)         |               ;

exists ([x]=2 /\ 1:rbx=1)
Generated assembler
EOF
cat S+pontna+po.t
$KIT_WRAP ./S+pontna+po.exe -q $LITMUSOPTS || echo "KIT: S+pontna+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+pontna+ponaa.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+pontna+ponaa.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+pontna+ponaa

{
 0:rax=x;
}
 P0                  | P1             ;
 movl $2,%ebx        | movl (y),%ebx  ;
 movntil %ebx,(%rax) | movl $1,%ecx   ;
 movl $1,(y)         | xchgl (x),%ecx ;

exists ([x]=2 /\ 1:rbx=1 /\ 1:rcx=0)
Generated assembler
EOF
cat S+pontna+ponaa.t
$KIT_WRAP ./S+pontna+ponaa.exe -q $LITMUSOPTS || echo "KIT: S+pontna+ponaa.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+pontna+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+pontna+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+pontna+ponant

{
 0:rax=x;
 1:rax=x;
}
 P0                  | P1                  ;
 movl $2,%ebx        | movl (y),%ebx       ;
 movntil %ebx,(%rax) | movl $1,%ecx        ;
 movl $1,(y)         | movntil %ecx,(%rax) ;

exists ([x]=2 /\ 1:rbx=1)
Generated assembler
EOF
cat S+pontna+ponant.t
$KIT_WRAP ./S+pontna+ponant.exe -q $LITMUSOPTS || echo "KIT: S+pontna+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+pontna+sfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+pontna+sfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+pontna+sfence

{
 0:rax=x;
}
 P0                  | P1            ;
 movl $2,%ebx        | movl (y),%ebx ;
 movntil %ebx,(%rax) | sfence        ;
 movl $1,(y)         | movl $1,(x)   ;

exists ([x]=2 /\ 1:rbx=1)
Generated assembler
EOF
cat S+pontna+sfence.t
$KIT_WRAP ./S+pontna+sfence.exe -q $LITMUSOPTS || echo "KIT: S+pontna+sfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+sfence+ponant.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/S+sfence+ponant.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+sfence+ponant

{
 1:rbx=x;
}
 P0          | P1                  ;
 movl $2,(x) | movl (y),%eax       ;
 sfence      | movl $1,%ecx        ;
 movl $1,(y) | movntil %ecx,(%rbx) ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+sfence+ponant.t
$KIT_WRAP ./S+sfence+ponant.exe -q $LITMUSOPTS || echo "KIT: S+sfence+ponant.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+lfence+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/SB+lfence+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+lfence+pontna

{
 1:rax=y;
}
 P0            | P1                  ;
 movl $1,(x)   | movl $1,%ebx        ;
 lfence        | movntil %ebx,(%rax) ;
 movl (y),%eax | movl (x),%ecx       ;

exists (0:rax=0 /\ 1:rcx=0)
Generated assembler
EOF
cat SB+lfence+pontna.t
$KIT_WRAP ./SB+lfence+pontna.exe -q $LITMUSOPTS || echo "KIT: SB+lfence+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+mfence+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/SB+mfence+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+mfence+pontna

{
 1:rax=y;
}
 P0            | P1                  ;
 movl $1,(x)   | movl $1,%ebx        ;
 mfence        | movntil %ebx,(%rax) ;
 movl (y),%eax | movl (x),%ecx       ;

exists (0:rax=0 /\ 1:rcx=0)
Generated assembler
EOF
cat SB+mfence+pontna.t
$KIT_WRAP ./SB+mfence+pontna.exe -q $LITMUSOPTS || echo "KIT: SB+mfence+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+po+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/SB+po+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+po+pontna

{
 1:rax=y;
}
 P0            | P1                  ;
 movl $1,(x)   | movl $1,%ebx        ;
 movl (y),%eax | movntil %ebx,(%rax) ;
               | movl (x),%ecx       ;

exists (0:rax=0 /\ 1:rcx=0)
Generated assembler
EOF
cat SB+po+pontna.t
$KIT_WRAP ./SB+po+pontna.exe -q $LITMUSOPTS || echo "KIT: SB+po+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+poana+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/SB+poana+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+poana+pontna

{
 1:rax=y;
}
 P0             | P1                  ;
 movl $1,%eax   | movl $1,%ebx        ;
 xchgl (x),%eax | movntil %ebx,(%rax) ;
 movl (y),%ebx  | movl (x),%ecx       ;

exists (0:rax=0 /\ 0:rbx=0 /\ 1:rcx=0)
Generated assembler
EOF
cat SB+poana+pontna.t
$KIT_WRAP ./SB+poana+pontna.exe -q $LITMUSOPTS || echo "KIT: SB+poana+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+pontnas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/SB+pontnas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+pontnas

{
 0:rax=x;
 1:rbx=y;
}
 P0                  | P1                  ;
 movl $1,%ebx        | movl $1,%ecx        ;
 movntil %ebx,(%rax) | movntil %ecx,(%rbx) ;
 movl (y),%ecx       | movl (x),%edx       ;

exists (0:rcx=0 /\ 1:rdx=0)
Generated assembler
EOF
cat SB+pontnas.t
$KIT_WRAP ./SB+pontnas.exe -q $LITMUSOPTS || echo "KIT: SB+pontnas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+sfence+pontna.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/SB+sfence+pontna.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+sfence+pontna

{
 1:rax=y;
}
 P0            | P1                  ;
 movl $1,(x)   | movl $1,%ebx        ;
 sfence        | movntil %ebx,(%rax) ;
 movl (y),%eax | movl (x),%ecx       ;

exists (0:rax=0 /\ 1:rcx=0)
Generated assembler
EOF
cat SB+sfence+pontna.t
$KIT_WRAP ./SB+sfence+pontna.exe -q $LITMUSOPTS || echo "KIT: SB+sfence+pontna.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ponant+lfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/WRC+ponant+lfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC+ponant+lfence

{
 0:rbx=y;
}
 P0                  | P1            | P2          ;
 movl (x),%eax       | movl (y),%eax | movl $1,(x) ;
 movl $1,%ecx        | lfence        |             ;
 movntil %ecx,(%rbx) | movl (x),%ecx |             ;

exists (0:rax=1 /\ 1:rax=1 /\ 1:rcx=0)
Generated assembler
EOF
cat WRC+ponant+lfence.t
$KIT_WRAP ./WRC+ponant+lfence.exe -q $LITMUSOPTS || echo "KIT: WRC+ponant+lfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ponant+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/WRC+ponant+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC+ponant+mfence

{
 0:rbx=y;
}
 P0                  | P1            | P2          ;
 movl (x),%eax       | movl (y),%eax | movl $1,(x) ;
 movl $1,%ecx        | mfence        |             ;
 movntil %ecx,(%rbx) | movl (x),%ecx |             ;

exists (0:rax=1 /\ 1:rax=1 /\ 1:rcx=0)
Generated assembler
EOF
cat WRC+ponant+mfence.t
$KIT_WRAP ./WRC+ponant+mfence.exe -q $LITMUSOPTS || echo "KIT: WRC+ponant+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ponant+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/WRC+ponant+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC+ponant+po

{
 0:rbx=y;
}
 P0                  | P1            | P2          ;
 movl (x),%eax       | movl (y),%eax | movl $1,(x) ;
 movl $1,%ecx        | movl (x),%ecx |             ;
 movntil %ecx,(%rbx) |               |             ;

exists (0:rax=1 /\ 1:rax=1 /\ 1:rcx=0)
Generated assembler
EOF
cat WRC+ponant+po.t
$KIT_WRAP ./WRC+ponant+po.exe -q $LITMUSOPTS || echo "KIT: WRC+ponant+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ponant+sfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/x86_64-nt/WRC+ponant+sfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC+ponant+sfence

{
 0:rbx=y;
}
 P0                  | P1            | P2          ;
 movl (x),%eax       | movl (y),%eax | movl $1,(x) ;
 movl $1,%ecx        | sfence        |             ;
 movntil %ecx,(%rbx) | movl (x),%ecx |             ;

exists (0:rax=1 /\ 1:rax=1 /\ 1:rcx=0)
Generated assembler
EOF
cat WRC+ponant+sfence.t
$KIT_WRAP ./WRC+ponant+sfence.exe -q $LITMUSOPTS || echo "KIT: WRC+ponant+sfence.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/x86_64-linux-second.cfg -o ../stress/x86_64-linux-second/src/corpus_x86_64-nt corpus/x86_64-nt/2+2W+lfence+ponant.litmus corpus/x86_64-nt/2+2W+lfence+pontna.litmus corpus/x86_64-nt/2+2W+mfence+ponant.litmus corpus/x86_64-nt/2+2W+mfence+pontna.litmus corpus/x86_64-nt/2+2W+po+ponant.litmus corpus/x86_64-nt/2+2W+po+pontna.litmus corpus/x86_64-nt/2+2W+poaa+pontna.litmus corpus/x86_64-nt/2+2W+poana+pontna.litmus corpus/x86_64-nt/2+2W+ponaa+ponant.litmus corpus/x86_64-nt/2+2W+ponaa+pontna.litmus corpus/x86_64-nt/2+2W+ponant+poaa.litmus corpus/x86_64-nt/2+2W+ponant+poana.litmus corpus/x86_64-nt/2+2W+ponant+pontna.litmus corpus/x86_64-nt/2+2W+ponants.litmus corpus/x86_64-nt/2+2W+pontnas.litmus corpus/x86_64-nt/2+2W+sfence+ponant.litmus corpus/x86_64-nt/2+2W+sfence+pontna.litmus corpus/x86_64-nt/LB+lfence+ponant.litmus corpus/x86_64-nt/LB+mfence+ponant.litmus corpus/x86_64-nt/LB+po+ponant.litmus corpus/x86_64-nt/LB+ponaa+ponant.litmus corpus/x86_64-nt/LB+ponants.litmus corpus/x86_64-nt/LB+sfence+ponant.litmus corpus/x86_64-nt/MP+ponant+lfence.litmus corpus/x86_64-nt/MP+ponant+mfence.litmus corpus/x86_64-nt/MP+ponant+po.litmus corpus/x86_64-nt/MP+ponant+sfence.litmus corpus/x86_64-nt/MP+pontna+lfence.litmus corpus/x86_64-nt/MP+pontna+mfence.litmus corpus/x86_64-nt/MP+pontna+po.litmus corpus/x86_64-nt/MP+pontna+sfence.litmus corpus/x86_64-nt/MP-xchg+ponant+rmw-lfence.litmus corpus/x86_64-nt/MP-xchg+ponant+rmw-mfence.litmus corpus/x86_64-nt/MP-xchg+ponant+rmw-po.litmus corpus/x86_64-nt/MP-xchg+ponant+rmw-sfence.litmus corpus/x86_64-nt/MP-xchg+ponant+rmwnaa-poana.litmus corpus/x86_64-nt/MP-xchg+ponant+rmwnant-pontna.litmus corpus/x86_64-nt/MP-xchg+pontna+rmw-lfence.litmus corpus/x86_64-nt/MP-xchg+pontna+rmw-mfence.litmus corpus/x86_64-nt/MP-xchg+pontna+rmw-po.litmus corpus/x86_64-nt/MP-xchg+pontna+rmw-sfence.litmus corpus/x86_64-nt/MP-xchg+pontna+rmwnaa-poana.litmus corpus/x86_64-nt/MP-xchg+pontna+rmwnant-pontna.litmus corpus/x86_64-nt/R+lfence+pontna.litmus corpus/x86_64-nt/R+mfence+pontna.litmus corpus/x86_64-nt/R+po+pontna.litmus corpus/x86_64-nt/R+poaa+pontna.litmus corpus/x86_64-nt/R+poana+pontna.litmus corpus/x86_64-nt/R+ponaa+pontna.litmus corpus/x86_64-nt/R+ponant+lfence.litmus corpus/x86_64-nt/R+ponant+mfence.litmus corpus/x86_64-nt/R+ponant+po.litmus corpus/x86_64-nt/R+ponant+poana.litmus corpus/x86_64-nt/R+ponant+pontna.litmus corpus/x86_64-nt/R+ponant+sfence.litmus corpus/x86_64-nt/R+pontna+lfence.litmus corpus/x86_64-nt/R+pontna+mfence.litmus corpus/x86_64-nt/R+pontna+po.litmus corpus/x86_64-nt/R+pontna+poana.litmus corpus/x86_64-nt/R+pontna+sfence.litmus corpus/x86_64-nt/R+pontnas.litmus corpus/x86_64-nt/R+sfence+pontna.litmus corpus/x86_64-nt/RWC+lfence+pontna.litmus corpus/x86_64-nt/RWC+mfence+pontna.litmus corpus/x86_64-nt/RWC+po+pontna.litmus corpus/x86_64-nt/RWC+sfence+pontna.litmus corpus/x86_64-nt/S+lfence+ponant.litmus corpus/x86_64-nt/S+mfence+ponant.litmus corpus/x86_64-nt/S+po+ponant.litmus corpus/x86_64-nt/S+poaa+ponant.litmus corpus/x86_64-nt/S+poana+ponant.litmus corpus/x86_64-nt/S+ponaa+ponant.litmus corpus/x86_64-nt/S+ponant+lfence.litmus corpus/x86_64-nt/S+ponant+mfence.litmus corpus/x86_64-nt/S+ponant+po.litmus corpus/x86_64-nt/S+ponant+ponaa.litmus corpus/x86_64-nt/S+ponant+sfence.litmus corpus/x86_64-nt/S+ponants.litmus corpus/x86_64-nt/S+pontna+lfence.litmus corpus/x86_64-nt/S+pontna+mfence.litmus corpus/x86_64-nt/S+pontna+po.litmus corpus/x86_64-nt/S+pontna+ponaa.litmus corpus/x86_64-nt/S+pontna+ponant.litmus corpus/x86_64-nt/S+pontna+sfence.litmus corpus/x86_64-nt/S+sfence+ponant.litmus corpus/x86_64-nt/SB+lfence+pontna.litmus corpus/x86_64-nt/SB+mfence+pontna.litmus corpus/x86_64-nt/SB+po+pontna.litmus corpus/x86_64-nt/SB+poana+pontna.litmus corpus/x86_64-nt/SB+pontnas.litmus corpus/x86_64-nt/SB+sfence+pontna.litmus corpus/x86_64-nt/WRC+ponant+lfence.litmus corpus/x86_64-nt/WRC+ponant+mfence.litmus corpus/x86_64-nt/WRC+ponant+po.litmus corpus/x86_64-nt/WRC+ponant+sfence.litmus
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
