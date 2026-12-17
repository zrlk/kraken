#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f SB+ldset-fences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/lse_sb/SB+ldset-fences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+ldset-fences
"SB: each thread STR 1 to its own location, LDSET on a private third location, then LDR of the other. Control for SB+ldsetal-fences: LDSET has no acquire/release semantics. Expected: allowed (both models: Sometimes)"

{
 0:X1=x; 0:X2=y; 0:X4=z0;
 1:X1=y; 1:X2=x; 1:X4=z1;
}
 P0               | P1               ;
 MOV W0,#1        | MOV W0,#1        ;
 STR W0,[X1]      | STR W0,[X1]      ;
 LDSET W0,W5,[X4] | LDSET W0,W5,[X4] ;
 LDR W3,[X2]      | LDR W3,[X2]      ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+ldset-fences.t
$KIT_WRAP ./SB+ldset-fences.exe -q $LITMUSOPTS || echo "KIT: SB+ldset-fences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+ldsetal-fences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/lse_sb/SB+ldsetal-fences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+ldsetal-fences
"SB: each thread STR 1 to its own location, LDSETAL on a private third location, then LDR of the other. Expected: forbidden (inferred from the models, not yet run on hardware: an LSE *AL RMW acts as a full barrier between the STR and the LDR)"

{
 0:X1=x; 0:X2=y; 0:X4=z0;
 1:X1=y; 1:X2=x; 1:X4=z1;
}
 P0                 | P1                 ;
 MOV W0,#1          | MOV W0,#1          ;
 STR W0,[X1]        | STR W0,[X1]        ;
 LDSETAL W0,W5,[X4] | LDSETAL W0,W5,[X4] ;
 LDR W3,[X2]        | LDR W3,[X2]        ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+ldsetal-fences.t
$KIT_WRAP ./SB+ldsetal-fences.exe -q $LITMUSOPTS || echo "KIT: SB+ldsetal-fences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+ldsetals.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/lse_sb/SB+ldsetals.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+ldsetals
"SB: each thread LDSETAL 1 to its own location, then LDR of the other. Expected: forbidden (inferred from the models, not yet run on hardware: an LSE *AL RMW orders its write before po-later loads)"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0                 | P1                 ;
 MOV W0,#1          | MOV W0,#1          ;
 LDSETAL W0,W5,[X1] | LDSETAL W0,W5,[X1] ;
 LDR W3,[X2]        | LDR W3,[X2]        ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+ldsetals.t
$KIT_WRAP ./SB+ldsetals.exe -q $LITMUSOPTS || echo "KIT: SB+ldsetals.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+ldsets.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/lse_sb/SB+ldsets.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+ldsets
"SB: each thread LDSET 1 to its own location, then LDR of the other. Control for SB+ldsetals: LDSET has no acquire/release semantics. Expected: allowed (both models: Sometimes)"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0               | P1               ;
 MOV W0,#1        | MOV W0,#1        ;
 LDSET W0,W5,[X1] | LDSET W0,W5,[X1] ;
 LDR W3,[X2]      | LDR W3,[X2]      ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+ldsets.t
$KIT_WRAP ./SB+ldsets.exe -q $LITMUSOPTS || echo "KIT: SB+ldsets.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+swp-fences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/lse_sb/SB+swp-fences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+swp-fences
"SB: each thread STR 1 to its own location, SWP on a private third location, then LDR of the other. Control for SB+swpal-fences: SWP has no acquire/release semantics. Expected: allowed (both models: Sometimes)"

{
 0:X1=x; 0:X2=y; 0:X4=z0;
 1:X1=y; 1:X2=x; 1:X4=z1;
}
 P0             | P1             ;
 MOV W0,#1      | MOV W0,#1      ;
 STR W0,[X1]    | STR W0,[X1]    ;
 SWP W0,W5,[X4] | SWP W0,W5,[X4] ;
 LDR W3,[X2]    | LDR W3,[X2]    ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+swp-fences.t
$KIT_WRAP ./SB+swp-fences.exe -q $LITMUSOPTS || echo "KIT: SB+swp-fences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+swpal-fences.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/lse_sb/SB+swpal-fences.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+swpal-fences
"SB: each thread STR 1 to its own location, SWPAL on a private third location, then LDR of the other. Expected: forbidden (inferred from the models, not yet run on hardware: an LSE *AL RMW acts as a full barrier between the STR and the LDR)"

{
 0:X1=x; 0:X2=y; 0:X4=z0;
 1:X1=y; 1:X2=x; 1:X4=z1;
}
 P0               | P1               ;
 MOV W0,#1        | MOV W0,#1        ;
 STR W0,[X1]      | STR W0,[X1]      ;
 SWPAL W0,W5,[X4] | SWPAL W0,W5,[X4] ;
 LDR W3,[X2]      | LDR W3,[X2]      ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+swpal-fences.t
$KIT_WRAP ./SB+swpal-fences.exe -q $LITMUSOPTS || echo "KIT: SB+swpal-fences.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+swpals.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/lse_sb/SB+swpals.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+swpals
"SB: each thread SWPAL 1 to its own location, then LDR of the other. Expected: forbidden (inferred from the models, not yet run on hardware: an LSE *AL RMW orders its write before po-later loads)"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0               | P1               ;
 MOV W0,#1        | MOV W0,#1        ;
 SWPAL W0,W5,[X1] | SWPAL W0,W5,[X1] ;
 LDR W3,[X2]      | LDR W3,[X2]      ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+swpals.t
$KIT_WRAP ./SB+swpals.exe -q $LITMUSOPTS || echo "KIT: SB+swpals.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+swps.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/lse_sb/SB+swps.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+swps
"SB: each thread SWP 1 to its own location, then LDR of the other. Control for SB+swpals: SWP has no acquire/release semantics. Expected: allowed (both models: Sometimes)"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0             | P1             ;
 MOV W0,#1      | MOV W0,#1      ;
 SWP W0,W5,[X1] | SWP W0,W5,[X1] ;
 LDR W3,[X2]    | LDR W3,[X2]    ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+swps.t
$KIT_WRAP ./SB+swps.exe -q $LITMUSOPTS || echo "KIT: SB+swps.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/probe_lse_sb probe/lse_sb/SB+ldset-fences.litmus probe/lse_sb/SB+ldsetal-fences.litmus probe/lse_sb/SB+ldsetals.litmus probe/lse_sb/SB+ldsets.litmus probe/lse_sb/SB+swp-fences.litmus probe/lse_sb/SB+swpal-fences.litmus probe/lse_sb/SB+swpals.litmus probe/lse_sb/SB+swps.litmus
Parameters
#define SIZE_OF_TEST 5000
#define NUMBER_OF_RUN 200
#define AVAIL 0
#define STRIDE 1
#define MAX_LOOP 0
/* gcc options: -D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread */
/* barrier: userfence */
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
