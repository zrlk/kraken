#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/2+2W+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+mfence+po
"MFencedWW Coe PodWW Coe"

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
% Results for weakcore/gen-x86/2+2W+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 2+2W+mfences
"MFencedWW Coe MFencedWW Coe"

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
% Results for weakcore/gen-x86/2+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f CoRR+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/CoRR+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoRR+mfences
"Rfe MFencesRR Fre"

{
}
 P0          | P1            ;
 movl $1,(x) | movl (x),%eax ;
             | mfence        ;
             | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat CoRR+mfences.t
$KIT_WRAP ./CoRR+mfences.exe -q $LITMUSOPTS || echo "KIT: CoRR+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRR.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/CoRR.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoRR
"Rfe PosRR Fre"

{
}
 P0          | P1            ;
 movl $1,(x) | movl (x),%eax ;
             | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0)
Generated assembler
EOF
cat CoRR.t
$KIT_WRAP ./CoRR.exe -q $LITMUSOPTS || echo "KIT: CoRR.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRW1+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/CoRW1+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoRW1+mfences
"Rfe MFencesRW Coe"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (x),%eax ;
             | mfence        ;
             | movl $1,(x)   ;

exists ([x]=1 /\ 1:rax=2)
Generated assembler
EOF
cat CoRW1+mfences.t
$KIT_WRAP ./CoRW1+mfences.exe -q $LITMUSOPTS || echo "KIT: CoRW1+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRW1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/CoRW1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoRW1
"Rfe PosRW Coe"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (x),%eax ;
             | movl $1,(x)   ;

exists ([x]=1 /\ 1:rax=2)
Generated assembler
EOF
cat CoRW1.t
$KIT_WRAP ./CoRW1.exe -q $LITMUSOPTS || echo "KIT: CoRW1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRW2+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/CoRW2+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoRW2+mfences
"MFencesWW Rfe Fre"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (x),%eax ;
 mfence      |               ;
 movl $1,(x) |               ;

exists ([x]=1 /\ 1:rax=1)
Generated assembler
EOF
cat CoRW2+mfences.t
$KIT_WRAP ./CoRW2+mfences.exe -q $LITMUSOPTS || echo "KIT: CoRW2+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRW2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/CoRW2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoRW2
"PosWW Rfe Fre"

{
}
 P0          | P1            ;
 movl $2,(x) | movl (x),%eax ;
 movl $1,(x) |               ;

exists ([x]=1 /\ 1:rax=1)
Generated assembler
EOF
cat CoRW2.t
$KIT_WRAP ./CoRW2.exe -q $LITMUSOPTS || echo "KIT: CoRW2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoWR+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/CoWR+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoWR+mfences
"Coe MFencesWR Fre"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(x)   ;
             | mfence        ;
             | movl (x),%eax ;

exists ([x]=2 /\ 1:rax=0)
Generated assembler
EOF
cat CoWR+mfences.t
$KIT_WRAP ./CoWR+mfences.exe -q $LITMUSOPTS || echo "KIT: CoWR+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoWR.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/CoWR.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoWR
"Coe PosWR Fre"

{
}
 P0          | P1            ;
 movl $1,(x) | movl $2,(x)   ;
             | movl (x),%eax ;

exists ([x]=2 /\ 1:rax=0)
Generated assembler
EOF
cat CoWR.t
$KIT_WRAP ./CoWR.exe -q $LITMUSOPTS || echo "KIT: CoWR.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoWW+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/CoWW+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoWW+mfences
"MFencesWW Coe"

{
}
 P0          ;
 movl $2,(x) ;
 mfence      ;
 movl $1,(x) ;

exists ([x]=1)
Generated assembler
EOF
cat CoWW+mfences.t
$KIT_WRAP ./CoWW+mfences.exe -q $LITMUSOPTS || echo "KIT: CoWW+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoWW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/CoWW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 CoWW
"PosWW Coe"

{
}
 P0          ;
 movl $2,(x) ;
 movl $1,(x) ;

exists ([x]=1)
Generated assembler
EOF
cat CoWW.t
$KIT_WRAP ./CoWW.exe -q $LITMUSOPTS || echo "KIT: CoWW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Exch+rmw-mfence+rmw-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/Exch+rmw-mfence+rmw-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 Exch+rmw-mfence+rmw-po
"Exch MFencedWW Rfe Exch PodWW Rfe"

{
}
 P0             | P1             ;
 movl $2,%eax   | movl $2,%eax   ;
 xchgl (x),%eax | xchgl (y),%eax ;
 mfence         | movl $1,(x)    ;
 movl $1,(y)    |                ;

exists ([x]=2 /\ [y]=2 /\ 0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat Exch+rmw-mfence+rmw-po.t
$KIT_WRAP ./Exch+rmw-mfence+rmw-po.exe -q $LITMUSOPTS || echo "KIT: Exch+rmw-mfence+rmw-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Exch+rmw-mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/Exch+rmw-mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 Exch+rmw-mfences
"Exch MFencedWW Rfe Exch MFencedWW Rfe"

{
}
 P0             | P1             ;
 movl $2,%eax   | movl $2,%eax   ;
 xchgl (x),%eax | xchgl (y),%eax ;
 mfence         | mfence         ;
 movl $1,(y)    | movl $1,(x)    ;

exists ([x]=2 /\ [y]=2 /\ 0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat Exch+rmw-mfences.t
$KIT_WRAP ./Exch+rmw-mfences.exe -q $LITMUSOPTS || echo "KIT: Exch+rmw-mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Exch+rmw-pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/Exch+rmw-pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 Exch+rmw-pos
"Exch PodWW Rfe Exch PodWW Rfe"

{
}
 P0             | P1             ;
 movl $2,%eax   | movl $2,%eax   ;
 xchgl (x),%eax | xchgl (y),%eax ;
 movl $1,(y)    | movl $1,(x)    ;

exists ([x]=2 /\ [y]=2 /\ 0:rax=1 /\ 1:rax=1)
Generated assembler
EOF
cat Exch+rmw-pos.t
$KIT_WRAP ./Exch+rmw-pos.exe -q $LITMUSOPTS || echo "KIT: Exch+rmw-pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ExchMP+rmw-mfence+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ExchMP+rmw-mfence+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ExchMP+rmw-mfence+mfence
"Rfe Exch MFencedWW Rfe MFencedRR Fre"

{
}
 P0          | P1             | P2            ;
 movl $1,(x) | movl $2,%eax   | movl (y),%eax ;
             | xchgl (x),%eax | mfence        ;
             | mfence         | movl (x),%ebx ;
             | movl $1,(y)    |               ;

exists ([x]=2 /\ 1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat ExchMP+rmw-mfence+mfence.t
$KIT_WRAP ./ExchMP+rmw-mfence+mfence.exe -q $LITMUSOPTS || echo "KIT: ExchMP+rmw-mfence+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ExchMP+rmw-mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ExchMP+rmw-mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ExchMP+rmw-mfence+po
"Rfe Exch MFencedWW Rfe PodRR Fre"

{
}
 P0          | P1             | P2            ;
 movl $1,(x) | movl $2,%eax   | movl (y),%eax ;
             | xchgl (x),%eax | movl (x),%ebx ;
             | mfence         |               ;
             | movl $1,(y)    |               ;

exists ([x]=2 /\ 1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat ExchMP+rmw-mfence+po.t
$KIT_WRAP ./ExchMP+rmw-mfence+po.exe -q $LITMUSOPTS || echo "KIT: ExchMP+rmw-mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ExchMP+rmw-po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ExchMP+rmw-po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ExchMP+rmw-po+mfence
"Rfe Exch PodWW Rfe MFencedRR Fre"

{
}
 P0          | P1             | P2            ;
 movl $1,(x) | movl $2,%eax   | movl (y),%eax ;
             | xchgl (x),%eax | mfence        ;
             | movl $1,(y)    | movl (x),%ebx ;

exists ([x]=2 /\ 1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat ExchMP+rmw-po+mfence.t
$KIT_WRAP ./ExchMP+rmw-po+mfence.exe -q $LITMUSOPTS || echo "KIT: ExchMP+rmw-po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ExchMP+rmw-po+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ExchMP+rmw-po+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ExchMP+rmw-po+po
"Rfe Exch PodWW Rfe PodRR Fre"

{
}
 P0          | P1             | P2            ;
 movl $1,(x) | movl $2,%eax   | movl (y),%eax ;
             | xchgl (x),%eax | movl (x),%ebx ;
             | movl $1,(y)    |               ;

exists ([x]=2 /\ 1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat ExchMP+rmw-po+po.t
$KIT_WRAP ./ExchMP+rmw-po+po.exe -q $LITMUSOPTS || echo "KIT: ExchMP+rmw-po+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ExchS+mfence+rmw-mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ExchS+mfence+rmw-mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ExchS+mfence+rmw-mfence
"MFencedWW Rfe Exch MFencedWW Coe"

{
}
 P0          | P1             ;
 movl $2,(x) | movl $2,%eax   ;
 mfence      | xchgl (y),%eax ;
 movl $1,(y) | mfence         ;
             | movl $1,(x)    ;

exists ([x]=2 /\ [y]=2 /\ 1:rax=1)
Generated assembler
EOF
cat ExchS+mfence+rmw-mfence.t
$KIT_WRAP ./ExchS+mfence+rmw-mfence.exe -q $LITMUSOPTS || echo "KIT: ExchS+mfence+rmw-mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ExchS+mfence+rmw-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ExchS+mfence+rmw-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ExchS+mfence+rmw-po
"MFencedWW Rfe Exch PodWW Coe"

{
}
 P0          | P1             ;
 movl $2,(x) | movl $2,%eax   ;
 mfence      | xchgl (y),%eax ;
 movl $1,(y) | movl $1,(x)    ;

exists ([x]=2 /\ [y]=2 /\ 1:rax=1)
Generated assembler
EOF
cat ExchS+mfence+rmw-po.t
$KIT_WRAP ./ExchS+mfence+rmw-po.exe -q $LITMUSOPTS || echo "KIT: ExchS+mfence+rmw-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ExchS+po+rmw-mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ExchS+po+rmw-mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ExchS+po+rmw-mfence
"PodWW Rfe Exch MFencedWW Coe"

{
}
 P0          | P1             ;
 movl $2,(x) | movl $2,%eax   ;
 movl $1,(y) | xchgl (y),%eax ;
             | mfence         ;
             | movl $1,(x)    ;

exists ([x]=2 /\ [y]=2 /\ 1:rax=1)
Generated assembler
EOF
cat ExchS+po+rmw-mfence.t
$KIT_WRAP ./ExchS+po+rmw-mfence.exe -q $LITMUSOPTS || echo "KIT: ExchS+po+rmw-mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ExchS+po+rmw-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ExchS+po+rmw-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ExchS+po+rmw-po
"PodWW Rfe Exch PodWW Coe"

{
}
 P0          | P1             ;
 movl $2,(x) | movl $2,%eax   ;
 movl $1,(y) | xchgl (y),%eax ;
             | movl $1,(x)    ;

exists ([x]=2 /\ [y]=2 /\ 1:rax=1)
Generated assembler
EOF
cat ExchS+po+rmw-po.t
$KIT_WRAP ./ExchS+po+rmw-po.exe -q $LITMUSOPTS || echo "KIT: ExchS+po+rmw-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/IRIW+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 IRIW+mfence+po
"Rfe MFencedRR Fre Rfe PodRR Fre"

{
}
 P0          | P1            | P2          | P3            ;
 movl $1,(x) | movl (x),%eax | movl $1,(y) | movl (y),%eax ;
             | mfence        |             | movl (x),%ebx ;
             | movl (y),%ebx |             |               ;

exists (1:rax=1 /\ 1:rbx=0 /\ 3:rax=1 /\ 3:rbx=0)
Generated assembler
EOF
cat IRIW+mfence+po.t
$KIT_WRAP ./IRIW+mfence+po.exe -q $LITMUSOPTS || echo "KIT: IRIW+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/IRIW+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 IRIW+mfences
"Rfe MFencedRR Fre Rfe MFencedRR Fre"

{
}
 P0          | P1            | P2          | P3            ;
 movl $1,(x) | movl (x),%eax | movl $1,(y) | movl (y),%eax ;
             | mfence        |             | mfence        ;
             | movl (y),%ebx |             | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0 /\ 3:rax=1 /\ 3:rbx=0)
Generated assembler
EOF
cat IRIW+mfences.t
$KIT_WRAP ./IRIW+mfences.exe -q $LITMUSOPTS || echo "KIT: IRIW+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/IRIW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 IRIW
"Rfe PodRR Fre Rfe PodRR Fre"

{
}
 P0          | P1            | P2          | P3            ;
 movl $1,(x) | movl (x),%eax | movl $1,(y) | movl (y),%eax ;
             | movl (y),%ebx |             | movl (x),%ebx ;

exists (1:rax=1 /\ 1:rbx=0 /\ 3:rax=1 /\ 3:rbx=0)
Generated assembler
EOF
cat IRIW.t
$KIT_WRAP ./IRIW.exe -q $LITMUSOPTS || echo "KIT: IRIW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+mfence+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ISA2+mfence+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ISA2+mfence+mfence+po
"MFencedWW Rfe MFencedRW Rfe PodRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (y),%eax | movl (z),%eax ;
 mfence      | mfence        | movl (x),%ebx ;
 movl $1,(y) | movl $1,(z)   |               ;

exists (1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat ISA2+mfence+mfence+po.t
$KIT_WRAP ./ISA2+mfence+mfence+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+mfence+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+mfence+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ISA2+mfence+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ISA2+mfence+po+mfence
"MFencedWW Rfe PodRW Rfe MFencedRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (y),%eax | movl (z),%eax ;
 mfence      | movl $1,(z)   | mfence        ;
 movl $1,(y) |               | movl (x),%ebx ;

exists (1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat ISA2+mfence+po+mfence.t
$KIT_WRAP ./ISA2+mfence+po+mfence.exe -q $LITMUSOPTS || echo "KIT: ISA2+mfence+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+mfence+po+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ISA2+mfence+po+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ISA2+mfence+po+po
"MFencedWW Rfe PodRW Rfe PodRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (y),%eax | movl (z),%eax ;
 mfence      | movl $1,(z)   | movl (x),%ebx ;
 movl $1,(y) |               |               ;

exists (1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat ISA2+mfence+po+po.t
$KIT_WRAP ./ISA2+mfence+po+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+mfence+po+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ISA2+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ISA2+mfences
"MFencedWW Rfe MFencedRW Rfe MFencedRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (y),%eax | movl (z),%eax ;
 mfence      | mfence        | mfence        ;
 movl $1,(y) | movl $1,(z)   | movl (x),%ebx ;

exists (1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat ISA2+mfences.t
$KIT_WRAP ./ISA2+mfences.exe -q $LITMUSOPTS || echo "KIT: ISA2+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+mfence+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ISA2+po+mfence+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ISA2+po+mfence+mfence
"PodWW Rfe MFencedRW Rfe MFencedRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (y),%eax | movl (z),%eax ;
 movl $1,(y) | mfence        | mfence        ;
             | movl $1,(z)   | movl (x),%ebx ;

exists (1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat ISA2+po+mfence+mfence.t
$KIT_WRAP ./ISA2+po+mfence+mfence.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+mfence+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ISA2+po+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ISA2+po+mfence+po
"PodWW Rfe MFencedRW Rfe PodRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (y),%eax | movl (z),%eax ;
 movl $1,(y) | mfence        | movl (x),%ebx ;
             | movl $1,(z)   |               ;

exists (1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat ISA2+po+mfence+po.t
$KIT_WRAP ./ISA2+po+mfence+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ISA2+po+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ISA2+po+po+mfence
"PodWW Rfe PodRW Rfe MFencedRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (y),%eax | movl (z),%eax ;
 movl $1,(y) | movl $1,(z)   | mfence        ;
             |               | movl (x),%ebx ;

exists (1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat ISA2+po+po+mfence.t
$KIT_WRAP ./ISA2+po+po+mfence.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/ISA2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 ISA2
"PodWW Rfe PodRW Rfe PodRR Fre"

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

if [ ! -f LB+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/LB+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+mfence+po
"MFencedRW Rfe PodRW Rfe"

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
% Results for weakcore/gen-x86/LB+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 LB+mfences
"MFencedRW Rfe MFencedRW Rfe"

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
% Results for weakcore/gen-x86/LB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/MP+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+mfence+po
"MFencedWW Rfe PodRR Fre"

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
% Results for weakcore/gen-x86/MP+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+mfences
"MFencedWW Rfe MFencedRR Fre"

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
% Results for weakcore/gen-x86/MP+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 MP+po+mfence
"PodWW Rfe MFencedRR Fre"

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
% Results for weakcore/gen-x86/MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/R+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+mfence+po
"MFencedWW Coe PodWR Fre"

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
% Results for weakcore/gen-x86/R+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 R+mfences
"MFencedWW Coe MFencedWR Fre"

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
% Results for weakcore/gen-x86/R+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/R.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f S+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/S+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+mfence+po
"MFencedWW Rfe PodRW Coe"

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
% Results for weakcore/gen-x86/S+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+mfences
"MFencedWW Rfe MFencedRW Coe"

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
% Results for weakcore/gen-x86/S+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 S+po+mfence
"PodWW Rfe MFencedRW Coe"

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
% Results for weakcore/gen-x86/S.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/SB+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/SB+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f SB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/SB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f WRC+mfence+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/WRC+mfence+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC+mfence+po
"Rfe MFencedRW Rfe PodRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (x),%eax | movl (y),%eax ;
             | mfence        | movl (x),%ebx ;
             | movl $1,(y)   |               ;

exists (1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat WRC+mfence+po.t
$KIT_WRAP ./WRC+mfence+po.exe -q $LITMUSOPTS || echo "KIT: WRC+mfence+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+mfences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/WRC+mfences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC+mfences
"Rfe MFencedRW Rfe MFencedRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (x),%eax | movl (y),%eax ;
             | mfence        | mfence        ;
             | movl $1,(y)   | movl (x),%ebx ;

exists (1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat WRC+mfences.t
$KIT_WRAP ./WRC+mfences.exe -q $LITMUSOPTS || echo "KIT: WRC+mfences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+po+mfence.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/WRC+po+mfence.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 WRC+po+mfence
"Rfe PodRW Rfe MFencedRR Fre"

{
}
 P0          | P1            | P2            ;
 movl $1,(x) | movl (x),%eax | movl (y),%eax ;
             | movl $1,(y)   | mfence        ;
             |               | movl (x),%ebx ;

exists (1:rax=1 /\ 2:rax=1 /\ 2:rbx=0)
Generated assembler
EOF
cat WRC+po+mfence.t
$KIT_WRAP ./WRC+po+mfence.exe -q $LITMUSOPTS || echo "KIT: WRC+po+mfence.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen-x86/WRC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/x86_64-linux-second.cfg -o ../stress/x86_64-linux-second/src/weakcore_gen-x86 weakcore/gen-x86/2+2W+mfence+po.litmus weakcore/gen-x86/2+2W+mfences.litmus weakcore/gen-x86/2+2W.litmus weakcore/gen-x86/CoRR+mfences.litmus weakcore/gen-x86/CoRR.litmus weakcore/gen-x86/CoRW1+mfences.litmus weakcore/gen-x86/CoRW1.litmus weakcore/gen-x86/CoRW2+mfences.litmus weakcore/gen-x86/CoRW2.litmus weakcore/gen-x86/CoWR+mfences.litmus weakcore/gen-x86/CoWR.litmus weakcore/gen-x86/CoWW+mfences.litmus weakcore/gen-x86/CoWW.litmus weakcore/gen-x86/Exch+rmw-mfence+rmw-po.litmus weakcore/gen-x86/Exch+rmw-mfences.litmus weakcore/gen-x86/Exch+rmw-pos.litmus weakcore/gen-x86/ExchMP+rmw-mfence+mfence.litmus weakcore/gen-x86/ExchMP+rmw-mfence+po.litmus weakcore/gen-x86/ExchMP+rmw-po+mfence.litmus weakcore/gen-x86/ExchMP+rmw-po+po.litmus weakcore/gen-x86/ExchS+mfence+rmw-mfence.litmus weakcore/gen-x86/ExchS+mfence+rmw-po.litmus weakcore/gen-x86/ExchS+po+rmw-mfence.litmus weakcore/gen-x86/ExchS+po+rmw-po.litmus weakcore/gen-x86/IRIW+mfence+po.litmus weakcore/gen-x86/IRIW+mfences.litmus weakcore/gen-x86/IRIW.litmus weakcore/gen-x86/ISA2+mfence+mfence+po.litmus weakcore/gen-x86/ISA2+mfence+po+mfence.litmus weakcore/gen-x86/ISA2+mfence+po+po.litmus weakcore/gen-x86/ISA2+mfences.litmus weakcore/gen-x86/ISA2+po+mfence+mfence.litmus weakcore/gen-x86/ISA2+po+mfence+po.litmus weakcore/gen-x86/ISA2+po+po+mfence.litmus weakcore/gen-x86/ISA2.litmus weakcore/gen-x86/LB+mfence+po.litmus weakcore/gen-x86/LB+mfences.litmus weakcore/gen-x86/LB.litmus weakcore/gen-x86/MP+mfence+po.litmus weakcore/gen-x86/MP+mfences.litmus weakcore/gen-x86/MP+po+mfence.litmus weakcore/gen-x86/MP.litmus weakcore/gen-x86/R+mfence+po.litmus weakcore/gen-x86/R+mfences.litmus weakcore/gen-x86/R+po+mfence.litmus weakcore/gen-x86/R.litmus weakcore/gen-x86/S+mfence+po.litmus weakcore/gen-x86/S+mfences.litmus weakcore/gen-x86/S+po+mfence.litmus weakcore/gen-x86/S.litmus weakcore/gen-x86/SB+mfence+po.litmus weakcore/gen-x86/SB+mfences.litmus weakcore/gen-x86/SB.litmus weakcore/gen-x86/WRC+mfence+po.litmus weakcore/gen-x86/WRC+mfences.litmus weakcore/gen-x86/WRC+po+mfence.litmus weakcore/gen-x86/WRC.litmus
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
