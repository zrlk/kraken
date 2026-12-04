#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+lfence+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/2+2W+lfence+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+lfence+mfence
"barrier test: 2+2W, P0 lfence, P1 mfence"

{
}
 P0          | P1          ;
 movl $1,(x) | movl $1,(y) ;
 lfence      | mfence      ;
 movl $2,(y) | movl $2,(x) ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+lfence+mfence.t
$KIT_WRAP ./2+2W+lfence+mfence.exe -q $LITMUSOPTS || echo "KIT: 2+2W+lfence+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+lfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/2+2W+lfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+lfences
"barrier test: 2+2W, P0 lfence, P1 lfence"

{
}
 P0          | P1          ;
 movl $1,(x) | movl $1,(y) ;
 lfence      | lfence      ;
 movl $2,(y) | movl $2,(x) ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+lfences.t
$KIT_WRAP ./2+2W+lfences.exe -q $LITMUSOPTS || echo "KIT: 2+2W+lfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/2+2W+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+mfences
"barrier test: 2+2W, P0 mfence, P1 mfence"

{
}
 P0          | P1          ;
 movl $1,(x) | movl $1,(y) ;
 mfence      | mfence      ;
 movl $2,(y) | movl $2,(x) ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+mfences.t
$KIT_WRAP ./2+2W+mfences.exe -q $LITMUSOPTS || echo "KIT: 2+2W+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/2+2W+pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+pos
"barrier test: 2+2W, P0 no barrier, P1 no barrier"

{
}
 P0          | P1          ;
 movl $1,(x) | movl $1,(y) ;
 movl $2,(y) | movl $2,(x) ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+pos.t
$KIT_WRAP ./2+2W+pos.exe -q $LITMUSOPTS || echo "KIT: 2+2W+pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+sfence+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/2+2W+sfence+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+sfence+mfence
"barrier test: 2+2W, P0 sfence, P1 mfence"

{
}
 P0          | P1          ;
 movl $1,(x) | movl $1,(y) ;
 sfence      | mfence      ;
 movl $2,(y) | movl $2,(x) ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+sfence+mfence.t
$KIT_WRAP ./2+2W+sfence+mfence.exe -q $LITMUSOPTS || echo "KIT: 2+2W+sfence+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+sfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/2+2W+sfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+sfences
"barrier test: 2+2W, P0 sfence, P1 sfence"

{
}
 P0          | P1          ;
 movl $1,(x) | movl $1,(y) ;
 sfence      | sfence      ;
 movl $2,(y) | movl $2,(x) ;

exists ([x]=1 /\ [y]=1)
Generated assembler
EOF
cat 2+2W+sfences.t
$KIT_WRAP ./2+2W+sfences.exe -q $LITMUSOPTS || echo "KIT: 2+2W+sfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+lfence+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/MP+lfence+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+lfence+mfence
"barrier test: MP, P0 lfence, P1 mfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl (y),%eax ;
 lfence      | mfence        ;
 movl $1,(y) | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat MP+lfence+mfence.t
$KIT_WRAP ./MP+lfence+mfence.exe -q $LITMUSOPTS || echo "KIT: MP+lfence+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+lfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/MP+lfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+lfences
"barrier test: MP, P0 lfence, P1 lfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl (y),%eax ;
 lfence      | lfence        ;
 movl $1,(y) | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat MP+lfences.t
$KIT_WRAP ./MP+lfences.exe -q $LITMUSOPTS || echo "KIT: MP+lfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+mfence+lfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/MP+mfence+lfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+mfence+lfence
"barrier test: MP, P0 mfence, P1 lfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl (y),%eax ;
 mfence      | lfence        ;
 movl $1,(y) | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat MP+mfence+lfence.t
$KIT_WRAP ./MP+mfence+lfence.exe -q $LITMUSOPTS || echo "KIT: MP+mfence+lfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+mfence+sfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/MP+mfence+sfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+mfence+sfence
"barrier test: MP, P0 mfence, P1 sfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl (y),%eax ;
 mfence      | sfence        ;
 movl $1,(y) | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat MP+mfence+sfence.t
$KIT_WRAP ./MP+mfence+sfence.exe -q $LITMUSOPTS || echo "KIT: MP+mfence+sfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/MP+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+mfences
"barrier test: MP, P0 mfence, P1 mfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl (y),%eax ;
 mfence      | mfence        ;
 movl $1,(y) | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat MP+mfences.t
$KIT_WRAP ./MP+mfences.exe -q $LITMUSOPTS || echo "KIT: MP+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/MP+pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+pos
"barrier test: MP, P0 no barrier, P1 no barrier"

{
}
 P0          | P1            ;
 movl $1,(x) | movl (y),%eax ;
 movl $1,(y) | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat MP+pos.t
$KIT_WRAP ./MP+pos.exe -q $LITMUSOPTS || echo "KIT: MP+pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+sfence+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/MP+sfence+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+sfence+mfence
"barrier test: MP, P0 sfence, P1 mfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl (y),%eax ;
 sfence      | mfence        ;
 movl $1,(y) | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat MP+sfence+mfence.t
$KIT_WRAP ./MP+sfence+mfence.exe -q $LITMUSOPTS || echo "KIT: MP+sfence+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+sfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/MP+sfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+sfences
"barrier test: MP, P0 sfence, P1 sfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl (y),%eax ;
 sfence      | sfence        ;
 movl $1,(y) | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat MP+sfences.t
$KIT_WRAP ./MP+sfences.exe -q $LITMUSOPTS || echo "KIT: MP+sfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+lfence+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/R+lfence+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+lfence+mfence
"barrier test: R, P0 lfence, P1 mfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 lfence      | mfence        ;
 movl $1,(y) | movl (x),%eax ;

exists ([y]=2 /\ 1:rax=0)
Generated assembler
EOF
cat R+lfence+mfence.t
$KIT_WRAP ./R+lfence+mfence.exe -q $LITMUSOPTS || echo "KIT: R+lfence+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+lfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/R+lfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+lfences
"barrier test: R, P0 lfence, P1 lfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 lfence      | lfence        ;
 movl $1,(y) | movl (x),%eax ;

exists ([y]=2 /\ 1:rax=0)
Generated assembler
EOF
cat R+lfences.t
$KIT_WRAP ./R+lfences.exe -q $LITMUSOPTS || echo "KIT: R+lfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+mfence+lfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/R+mfence+lfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+mfence+lfence
"barrier test: R, P0 mfence, P1 lfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 mfence      | lfence        ;
 movl $1,(y) | movl (x),%eax ;

exists ([y]=2 /\ 1:rax=0)
Generated assembler
EOF
cat R+mfence+lfence.t
$KIT_WRAP ./R+mfence+lfence.exe -q $LITMUSOPTS || echo "KIT: R+mfence+lfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+mfence+sfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/R+mfence+sfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+mfence+sfence
"barrier test: R, P0 mfence, P1 sfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 mfence      | sfence        ;
 movl $1,(y) | movl (x),%eax ;

exists ([y]=2 /\ 1:rax=0)
Generated assembler
EOF
cat R+mfence+sfence.t
$KIT_WRAP ./R+mfence+sfence.exe -q $LITMUSOPTS || echo "KIT: R+mfence+sfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/R+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+mfences
"barrier test: R, P0 mfence, P1 mfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 mfence      | mfence        ;
 movl $1,(y) | movl (x),%eax ;

exists ([y]=2 /\ 1:rax=0)
Generated assembler
EOF
cat R+mfences.t
$KIT_WRAP ./R+mfences.exe -q $LITMUSOPTS || echo "KIT: R+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/R+pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+pos
"barrier test: R, P0 no barrier, P1 no barrier"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 movl $1,(y) | movl (x),%eax ;

exists ([y]=2 /\ 1:rax=0)
Generated assembler
EOF
cat R+pos.t
$KIT_WRAP ./R+pos.exe -q $LITMUSOPTS || echo "KIT: R+pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+sfence+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/R+sfence+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+sfence+mfence
"barrier test: R, P0 sfence, P1 mfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 sfence      | mfence        ;
 movl $1,(y) | movl (x),%eax ;

exists ([y]=2 /\ 1:rax=0)
Generated assembler
EOF
cat R+sfence+mfence.t
$KIT_WRAP ./R+sfence+mfence.exe -q $LITMUSOPTS || echo "KIT: R+sfence+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+sfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/R+sfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+sfences
"barrier test: R, P0 sfence, P1 sfence"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 sfence      | sfence        ;
 movl $1,(y) | movl (x),%eax ;

exists ([y]=2 /\ 1:rax=0)
Generated assembler
EOF
cat R+sfences.t
$KIT_WRAP ./R+sfences.exe -q $LITMUSOPTS || echo "KIT: R+sfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+lfence+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/S+lfence+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+lfence+mfence
"barrier test: S, P0 lfence, P1 mfence"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (y),%eax ;
 lfence      | mfence        ;
 movl $1,(y) | movl $1,(x)   ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+lfence+mfence.t
$KIT_WRAP ./S+lfence+mfence.exe -q $LITMUSOPTS || echo "KIT: S+lfence+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+lfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/S+lfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+lfences
"barrier test: S, P0 lfence, P1 lfence"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (y),%eax ;
 lfence      | lfence        ;
 movl $1,(y) | movl $1,(x)   ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+lfences.t
$KIT_WRAP ./S+lfences.exe -q $LITMUSOPTS || echo "KIT: S+lfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+mfence+lfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/S+mfence+lfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+mfence+lfence
"barrier test: S, P0 mfence, P1 lfence"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (y),%eax ;
 mfence      | lfence        ;
 movl $1,(y) | movl $1,(x)   ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+mfence+lfence.t
$KIT_WRAP ./S+mfence+lfence.exe -q $LITMUSOPTS || echo "KIT: S+mfence+lfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+mfence+sfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/S+mfence+sfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+mfence+sfence
"barrier test: S, P0 mfence, P1 sfence"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (y),%eax ;
 mfence      | sfence        ;
 movl $1,(y) | movl $1,(x)   ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+mfence+sfence.t
$KIT_WRAP ./S+mfence+sfence.exe -q $LITMUSOPTS || echo "KIT: S+mfence+sfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/S+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+mfences
"barrier test: S, P0 mfence, P1 mfence"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (y),%eax ;
 mfence      | mfence        ;
 movl $1,(y) | movl $1,(x)   ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+mfences.t
$KIT_WRAP ./S+mfences.exe -q $LITMUSOPTS || echo "KIT: S+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/S+pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+pos
"barrier test: S, P0 no barrier, P1 no barrier"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (y),%eax ;
 movl $1,(y) | movl $1,(x)   ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+pos.t
$KIT_WRAP ./S+pos.exe -q $LITMUSOPTS || echo "KIT: S+pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+sfence+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/S+sfence+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+sfence+mfence
"barrier test: S, P0 sfence, P1 mfence"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (y),%eax ;
 sfence      | mfence        ;
 movl $1,(y) | movl $1,(x)   ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+sfence+mfence.t
$KIT_WRAP ./S+sfence+mfence.exe -q $LITMUSOPTS || echo "KIT: S+sfence+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+sfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/S+sfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+sfences
"barrier test: S, P0 sfence, P1 sfence"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (y),%eax ;
 sfence      | sfence        ;
 movl $1,(y) | movl $1,(x)   ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+sfences.t
$KIT_WRAP ./S+sfences.exe -q $LITMUSOPTS || echo "KIT: S+sfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+lfence+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/SB+lfence+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+lfence+mfence
"barrier test: SB, P0 lfence, P1 mfence"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 lfence        | mfence        ;
 movl (y),%eax | movl (x),%eax ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat SB+lfence+mfence.t
$KIT_WRAP ./SB+lfence+mfence.exe -q $LITMUSOPTS || echo "KIT: SB+lfence+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+lfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/SB+lfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+lfences
"barrier test: SB, P0 lfence, P1 lfence"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 lfence        | lfence        ;
 movl (y),%eax | movl (x),%eax ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat SB+lfences.t
$KIT_WRAP ./SB+lfences.exe -q $LITMUSOPTS || echo "KIT: SB+lfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/SB+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+mfences
"barrier test: SB, P0 mfence, P1 mfence"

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

if [ ! -f SB+pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/SB+pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+pos
"barrier test: SB, P0 no barrier, P1 no barrier"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 movl (y),%eax | movl (x),%eax ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat SB+pos.t
$KIT_WRAP ./SB+pos.exe -q $LITMUSOPTS || echo "KIT: SB+pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+sfence+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/SB+sfence+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+sfence+mfence
"barrier test: SB, P0 sfence, P1 mfence"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 sfence        | mfence        ;
 movl (y),%eax | movl (x),%eax ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat SB+sfence+mfence.t
$KIT_WRAP ./SB+sfence+mfence.exe -q $LITMUSOPTS || echo "KIT: SB+sfence+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+sfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for barrier-x86/SB+sfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+sfences
"barrier test: SB, P0 sfence, P1 sfence"

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 sfence        | sfence        ;
 movl (y),%eax | movl (x),%eax ;

exists (0:rax=0 /\ 1:rax=0)
Generated assembler
EOF
cat SB+sfences.t
$KIT_WRAP ./SB+sfences.exe -q $LITMUSOPTS || echo "KIT: SB+sfences.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/x86_64-linux-pairs.cfg -o ../stress/x86_64-linux-pairs/src/barrier-x86 barrier-x86/2+2W+lfence+mfence.litmus barrier-x86/2+2W+lfences.litmus barrier-x86/2+2W+mfences.litmus barrier-x86/2+2W+pos.litmus barrier-x86/2+2W+sfence+mfence.litmus barrier-x86/2+2W+sfences.litmus barrier-x86/MP+lfence+mfence.litmus barrier-x86/MP+lfences.litmus barrier-x86/MP+mfence+lfence.litmus barrier-x86/MP+mfence+sfence.litmus barrier-x86/MP+mfences.litmus barrier-x86/MP+pos.litmus barrier-x86/MP+sfence+mfence.litmus barrier-x86/MP+sfences.litmus barrier-x86/R+lfence+mfence.litmus barrier-x86/R+lfences.litmus barrier-x86/R+mfence+lfence.litmus barrier-x86/R+mfence+sfence.litmus barrier-x86/R+mfences.litmus barrier-x86/R+pos.litmus barrier-x86/R+sfence+mfence.litmus barrier-x86/R+sfences.litmus barrier-x86/S+lfence+mfence.litmus barrier-x86/S+lfences.litmus barrier-x86/S+mfence+lfence.litmus barrier-x86/S+mfence+sfence.litmus barrier-x86/S+mfences.litmus barrier-x86/S+pos.litmus barrier-x86/S+sfence+mfence.litmus barrier-x86/S+sfences.litmus barrier-x86/SB+lfence+mfence.litmus barrier-x86/SB+lfences.litmus barrier-x86/SB+mfences.litmus barrier-x86/SB+pos.litmus barrier-x86/SB+sfence+mfence.litmus barrier-x86/SB+sfences.litmus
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
