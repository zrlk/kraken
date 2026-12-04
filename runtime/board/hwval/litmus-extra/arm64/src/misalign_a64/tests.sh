#!/bin/sh
# litmus7-style driver: ./tests.sh [options for every test]
LITMUSOPTS="${@:-$LITMUSOPTS}"
date
# CPU flags a test needs (a test is skipped, and says so, if one is absent)
kit_flags=" $(awk -F: '/^flags/ {print $2; exit}' /proc/cpuinfo) "
kit_has() { case "$kit_flags" in *" $1 "*) return 0;; *) return 1;; esac; }

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for misalign-a64/U8o1+str+ldr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 U8o1+str+ldr
"plain 8-byte STR and LDR of a location at byte 1 of a 64-byte-aligned block: the Arm ARM makes an unaligned access single-copy atomic only per byte, Kraken makes it one event, so a torn value would be a finding"
{
uint64_t x;
0:X1=x; 0:X0=0xffffffffffffffff;
1:X1=x;
}
 P0           | P1           ;
 STR X0,[X1] | LDR X2,[X1] ;
exists (not (1:X2=0 \/ 1:X2=0xffffffffffffffff))
EOF
$KIT_WRAP ./U8o1+str+ldr.exe -q $LITMUSOPTS || echo "KIT: U8o1+str+ldr.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for misalign-a64/U8o1+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 U8o1+2W
"two plain 8-byte STRs to a location at byte 1 of a 64-byte-aligned block: the final value is one of the two stores in Kraken; mixed bytes would be a finding"
{
uint64_t x;
0:X1=x; 0:X0=0x1111111111111111;
1:X1=x; 1:X0=0x2222222222222222;
}
 P0           | P1           ;
 STR X0,[X1] | STR X0,[X1] ;
locations [x;]
exists (not (x=0x1111111111111111 \/ x=0x2222222222222222))
EOF
$KIT_WRAP ./U8o1+2W.exe -q $LITMUSOPTS || echo "KIT: U8o1+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for misalign-a64/U8o4+str+ldr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 U8o4+str+ldr
"plain 8-byte STR and LDR of a location at byte 4 of a 64-byte-aligned block: the Arm ARM makes an unaligned access single-copy atomic only per byte, Kraken makes it one event, so a torn value would be a finding"
{
uint64_t x;
0:X1=x; 0:X0=0xffffffffffffffff;
1:X1=x;
}
 P0           | P1           ;
 STR X0,[X1] | LDR X2,[X1] ;
exists (not (1:X2=0 \/ 1:X2=0xffffffffffffffff))
EOF
$KIT_WRAP ./U8o4+str+ldr.exe -q $LITMUSOPTS || echo "KIT: U8o4+str+ldr.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for misalign-a64/U8o4+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 U8o4+2W
"two plain 8-byte STRs to a location at byte 4 of a 64-byte-aligned block: the final value is one of the two stores in Kraken; mixed bytes would be a finding"
{
uint64_t x;
0:X1=x; 0:X0=0x1111111111111111;
1:X1=x; 1:X0=0x2222222222222222;
}
 P0           | P1           ;
 STR X0,[X1] | STR X0,[X1] ;
locations [x;]
exists (not (x=0x1111111111111111 \/ x=0x2222222222222222))
EOF
$KIT_WRAP ./U8o4+2W.exe -q $LITMUSOPTS || echo "KIT: U8o4+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for misalign-a64/U8o60+str+ldr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 U8o60+str+ldr
"plain 8-byte STR and LDR of a location at byte 60 of a 64-byte-aligned block (it straddles two cache lines): the Arm ARM makes an unaligned access single-copy atomic only per byte, Kraken makes it one event, so a torn value would be a finding"
{
uint64_t x;
0:X1=x; 0:X0=0xffffffffffffffff;
1:X1=x;
}
 P0           | P1           ;
 STR X0,[X1] | LDR X2,[X1] ;
exists (not (1:X2=0 \/ 1:X2=0xffffffffffffffff))
EOF
$KIT_WRAP ./U8o60+str+ldr.exe -q $LITMUSOPTS || echo "KIT: U8o60+str+ldr.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for misalign-a64/U8o60+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 U8o60+2W
"two plain 8-byte STRs to a location at byte 60 of a 64-byte-aligned block (it straddles two cache lines): the final value is one of the two stores in Kraken; mixed bytes would be a finding"
{
uint64_t x;
0:X1=x; 0:X0=0x1111111111111111;
1:X1=x; 1:X0=0x2222222222222222;
}
 P0           | P1           ;
 STR X0,[X1] | STR X0,[X1] ;
locations [x;]
exists (not (x=0x1111111111111111 \/ x=0x2222222222222222))
EOF
$KIT_WRAP ./U8o60+2W.exe -q $LITMUSOPTS || echo "KIT: U8o60+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for misalign-a64/U4o2+str+ldr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 U4o2+str+ldr
"plain 4-byte STR and LDR of a location at byte 2 of a 64-byte-aligned block: the Arm ARM makes an unaligned access single-copy atomic only per byte, Kraken makes it one event, so a torn value would be a finding"
{
uint32_t x;
0:X1=x; 0:X0=0xffffffff;
1:X1=x;
}
 P0           | P1           ;
 STR W0,[X1] | LDR W2,[X1] ;
exists (not (1:X2=0 \/ 1:X2=0xffffffff))
EOF
$KIT_WRAP ./U4o2+str+ldr.exe -q $LITMUSOPTS || echo "KIT: U4o2+str+ldr.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for misalign-a64/U4o2+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 U4o2+2W
"two plain 4-byte STRs to a location at byte 2 of a 64-byte-aligned block: the final value is one of the two stores in Kraken; mixed bytes would be a finding"
{
uint32_t x;
0:X1=x; 0:X0=0x11111111;
1:X1=x; 1:X0=0x22222222;
}
 P0           | P1           ;
 STR W0,[X1] | STR W0,[X1] ;
locations [x;]
exists (not (x=0x11111111 \/ x=0x22222222))
EOF
$KIT_WRAP ./U4o2+2W.exe -q $LITMUSOPTS || echo "KIT: U4o2+2W.exe exit status $?"
date
