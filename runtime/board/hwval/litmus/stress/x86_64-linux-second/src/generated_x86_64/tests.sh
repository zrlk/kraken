#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/2+2W+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+mfence+po

{
}
 P0          | P1          ;
 movl $2,(x) | movl $2,(y) ;
 mfence      | movl $1,(x) ;
 movl $1,(y) |             ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+mfence+po.t
$KIT_WRAP ./2+2W+mfence+po.exe -q $LITMUSOPTS || echo "KIT: 2+2W+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/2+2W+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+mfences

{
}
 P0          | P1          ;
 movl $2,(x) | movl $2,(y) ;
 mfence      | mfence      ;
 movl $1,(y) | movl $1,(x) ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+mfences.t
$KIT_WRAP ./2+2W+mfences.exe -q $LITMUSOPTS || echo "KIT: 2+2W+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/2+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f IRIW+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/IRIW+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 IRIW+mfence+po

{
}
 P0            | P1          | P2            | P3          ;
 movl (x),%eax | movl $1,(y) | movl (y),%eax | movl $1,(x) ;
 mfence        |             | movl (x),%ebx |             ;
 movl (y),%ebx |             |               |             ;

exists (0:rax=1 /\ 0:rbx=0 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat IRIW+mfence+po.t
$KIT_WRAP ./IRIW+mfence+po.exe -q $LITMUSOPTS || echo "KIT: IRIW+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/IRIW+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 IRIW+mfences

{
}
 P0            | P1          | P2            | P3          ;
 movl (x),%eax | movl $1,(y) | movl (y),%eax | movl $1,(x) ;
 mfence        |             | mfence        |             ;
 movl (y),%ebx |             | movl (x),%ebx |             ;

exists (0:rax=1 /\ 0:rbx=0 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat IRIW+mfences.t
$KIT_WRAP ./IRIW+mfences.exe -q $LITMUSOPTS || echo "KIT: IRIW+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/IRIW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f LB+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/LB+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+mfence+po

{
}
 P0            | P1            ;
 movl (x),%eax | movl (y),%eax ;
 mfence        | movl $1,(x)   ;
 movl $1,(y)   |               ;

exists (0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat LB+mfence+po.t
$KIT_WRAP ./LB+mfence+po.exe -q $LITMUSOPTS || echo "KIT: LB+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/LB+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+mfences

{
}
 P0            | P1            ;
 movl (x),%eax | movl (y),%eax ;
 mfence        | mfence        ;
 movl $1,(y)   | movl $1,(x)   ;

exists (0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat LB+mfences.t
$KIT_WRAP ./LB+mfences.exe -q $LITMUSOPTS || echo "KIT: LB+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/LB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/MP+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+mfence+po

{
}
 P0          | P1            ;
 movl $1,(x) | movl (y),%eax ;
 mfence      | movl (x),%ebx ;
 movl $1,(y) |               ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat MP+mfence+po.t
$KIT_WRAP ./MP+mfence+po.exe -q $LITMUSOPTS || echo "KIT: MP+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/MP+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+mfences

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

if [ ! -f MP+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/MP+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+po+mfence

{
}
 P0          | P1            ;
 movl $1,(x) | movl (y),%eax ;
 movl $1,(y) | mfence        ;
             | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat MP+po+mfence.t
$KIT_WRAP ./MP+po+mfence.exe -q $LITMUSOPTS || echo "KIT: MP+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/R+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+mfence+po

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(y)   ;
 mfence      | movl (x),%eax ;
 movl $1,(y) |               ;

exists ([y]=2 /\ 1:rax=0)
Generated assembler
EOF
cat R+mfence+po.t
$KIT_WRAP ./R+mfence+po.exe -q $LITMUSOPTS || echo "KIT: R+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/R+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+mfences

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

if [ ! -f R+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/R+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/R.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f RWC+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/RWC+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 RWC+mfence+po

{
}
 P0            | P1            | P2          ;
 movl (x),%eax | movl $1,(y)   | movl $1,(x) ;
 mfence        | movl (x),%eax |             ;
 movl (y),%ebx |               |             ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rax=0)
Generated assembler
EOF
cat RWC+mfence+po.t
$KIT_WRAP ./RWC+mfence+po.exe -q $LITMUSOPTS || echo "KIT: RWC+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/RWC+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 RWC+mfences

{
}
 P0            | P1            | P2          ;
 movl (x),%eax | movl $1,(y)   | movl $1,(x) ;
 mfence        | mfence        |             ;
 movl (y),%ebx | movl (x),%eax |             ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rax=0)
Generated assembler
EOF
cat RWC+mfences.t
$KIT_WRAP ./RWC+mfences.exe -q $LITMUSOPTS || echo "KIT: RWC+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f RWC+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/RWC+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/RWC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/S+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+mfence+po

{
}
 P0          | P1            ;
 movl $2,(x) | movl (y),%eax ;
 mfence      | movl $1,(x)   ;
 movl $1,(y) |               ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+mfence+po.t
$KIT_WRAP ./S+mfence+po.exe -q $LITMUSOPTS || echo "KIT: S+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/S+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+mfences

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

if [ ! -f S+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/S+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+po+mfence

{
}
 P0          | P1            ;
 movl $2,(x) | movl (y),%eax ;
 movl $1,(y) | mfence        ;
             | movl $1,(x)   ;

exists ([x]=2 /\ 1:rax=1)
Generated assembler
EOF
cat S+po+mfence.t
$KIT_WRAP ./S+po+mfence.exe -q $LITMUSOPTS || echo "KIT: S+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/S.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/SB+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/SB+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+rfi+rfi-mfence+rfi-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/SB+rfi+rfi-mfence+rfi-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+rfi+rfi-mfence+rfi-po

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 movl (x),%eax | movl (y),%eax ;
 mfence        | movl (x),%ebx ;
 movl (y),%ebx |               ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat SB+rfi+rfi-mfence+rfi-po.t
$KIT_WRAP ./SB+rfi+rfi-mfence+rfi-po.exe -q $LITMUSOPTS || echo "KIT: SB+rfi+rfi-mfence+rfi-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi+rfi-mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/SB+rfi+rfi-mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+rfi+rfi-mfences

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 movl (x),%eax | movl (y),%eax ;
 mfence        | mfence        ;
 movl (y),%ebx | movl (x),%ebx ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat SB+rfi+rfi-mfences.t
$KIT_WRAP ./SB+rfi+rfi-mfences.exe -q $LITMUSOPTS || echo "KIT: SB+rfi+rfi-mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi+rfi-pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/SB+rfi+rfi-pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 SB+rfi+rfi-pos

{
}
 P0            | P1            ;
 movl $1,(x)   | movl $1,(y)   ;
 movl (x),%eax | movl (y),%eax ;
 movl (y),%ebx | movl (x),%ebx ;

exists (0:rax=1 /\ 0:rbx=0 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat SB+rfi+rfi-pos.t
$KIT_WRAP ./SB+rfi+rfi-pos.exe -q $LITMUSOPTS || echo "KIT: SB+rfi+rfi-pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/SB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f WRC+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/WRC+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC+mfence+po

{
}
 P0            | P1            | P2          ;
 movl (x),%eax | movl (y),%eax | movl $1,(x) ;
 mfence        | movl (x),%ebx |             ;
 movl $1,(y)   |               |             ;

exists (0:rax=1 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat WRC+mfence+po.t
$KIT_WRAP ./WRC+mfence+po.exe -q $LITMUSOPTS || echo "KIT: WRC+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/WRC+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC+mfences

{
}
 P0            | P1            | P2          ;
 movl (x),%eax | movl (y),%eax | movl $1,(x) ;
 mfence        | mfence        |             ;
 movl $1,(y)   | movl (x),%ebx |             ;

exists (0:rax=1 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat WRC+mfences.t
$KIT_WRAP ./WRC+mfences.exe -q $LITMUSOPTS || echo "KIT: WRC+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/WRC+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC+po+mfence

{
}
 P0            | P1            | P2          ;
 movl (x),%eax | movl (y),%eax | movl $1,(x) ;
 movl $1,(y)   | mfence        |             ;
               | movl (x),%ebx |             ;

exists (0:rax=1 /\ 1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat WRC+po+mfence.t
$KIT_WRAP ./WRC+po+mfence.exe -q $LITMUSOPTS || echo "KIT: WRC+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/WRC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f WWC+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/WWC+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WWC+mfence+po

{
}
 P0            | P1            | P2          ;
 movl (x),%eax | movl $2,(y)   | movl $1,(x) ;
 mfence        | movl (x),%eax |             ;
 movl $1,(y)   |               |             ;

exists ([y]=2 /\ 0:rax=1 /\ 1:rax=0)
Generated assembler
EOF
cat WWC+mfence+po.t
$KIT_WRAP ./WWC+mfence+po.exe -q $LITMUSOPTS || echo "KIT: WWC+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WWC+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/WWC+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WWC+mfences

{
}
 P0            | P1            | P2          ;
 movl (x),%eax | movl $2,(y)   | movl $1,(x) ;
 mfence        | mfence        |             ;
 movl $1,(y)   | movl (x),%eax |             ;

exists ([y]=2 /\ 0:rax=1 /\ 1:rax=0)
Generated assembler
EOF
cat WWC+mfences.t
$KIT_WRAP ./WWC+mfences.exe -q $LITMUSOPTS || echo "KIT: WWC+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WWC+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/WWC+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WWC+po+mfence

{
}
 P0            | P1            | P2          ;
 movl (x),%eax | movl $2,(y)   | movl $1,(x) ;
 movl $1,(y)   | mfence        |             ;
               | movl (x),%eax |             ;

exists ([y]=2 /\ 0:rax=1 /\ 1:rax=0)
Generated assembler
EOF
cat WWC+po+mfence.t
$KIT_WRAP ./WWC+po+mfence.exe -q $LITMUSOPTS || echo "KIT: WWC+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WWC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for generated/x86_64/WWC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WWC

{
}
 P0            | P1            | P2          ;
 movl (x),%eax | movl $2,(y)   | movl $1,(x) ;
 movl $1,(y)   | movl (x),%eax |             ;

exists ([y]=2 /\ 0:rax=1 /\ 1:rax=0)
Generated assembler
EOF
cat WWC.t
$KIT_WRAP ./WWC.exe -q $LITMUSOPTS || echo "KIT: WWC.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/x86_64-linux-second.cfg -o ../stress/x86_64-linux-second/src/generated_x86_64 generated/x86_64/2+2W+mfence+po.litmus generated/x86_64/2+2W+mfences.litmus generated/x86_64/2+2W.litmus generated/x86_64/IRIW+mfence+po.litmus generated/x86_64/IRIW+mfences.litmus generated/x86_64/IRIW.litmus generated/x86_64/LB+mfence+po.litmus generated/x86_64/LB+mfences.litmus generated/x86_64/LB.litmus generated/x86_64/MP+mfence+po.litmus generated/x86_64/MP+mfences.litmus generated/x86_64/MP+po+mfence.litmus generated/x86_64/MP.litmus generated/x86_64/R+mfence+po.litmus generated/x86_64/R+mfences.litmus generated/x86_64/R+po+mfence.litmus generated/x86_64/R.litmus generated/x86_64/RWC+mfence+po.litmus generated/x86_64/RWC+mfences.litmus generated/x86_64/RWC+po+mfence.litmus generated/x86_64/RWC.litmus generated/x86_64/S+mfence+po.litmus generated/x86_64/S+mfences.litmus generated/x86_64/S+po+mfence.litmus generated/x86_64/S.litmus generated/x86_64/SB+mfence+po.litmus generated/x86_64/SB+mfences.litmus generated/x86_64/SB+rfi+rfi-mfence+rfi-po.litmus generated/x86_64/SB+rfi+rfi-mfences.litmus generated/x86_64/SB+rfi+rfi-pos.litmus generated/x86_64/SB.litmus generated/x86_64/WRC+mfence+po.litmus generated/x86_64/WRC+mfences.litmus generated/x86_64/WRC+po+mfence.litmus generated/x86_64/WRC.litmus generated/x86_64/WWC+mfence+po.litmus generated/x86_64/WWC+mfences.litmus generated/x86_64/WWC+po+mfence.litmus generated/x86_64/WWC.litmus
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
