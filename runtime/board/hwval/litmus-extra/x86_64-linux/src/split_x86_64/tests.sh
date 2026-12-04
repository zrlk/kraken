#!/bin/sh
# litmus7-style driver: ./tests.sh [options for every test]
LITMUSOPTS="${@:-$LITMUSOPTS}"
date
# CPU flags a test needs (a test is skipped, and says so, if one is absent)
kit_flags=" $(awk -F: '/^flags/ {print $2; exit}' /proc/cpuinfo) "
kit_has() { case "$kit_flags" in *" $1 "*) return 0;; *) return 1;; esac; }

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/Split8+movs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 Split8+movs
"8-byte store and load of a location that straddles a cache line (gen_extra.py places x at byte 60 of its line): Kraken makes each one access; the SDM does not promise atomicity, so a torn value is a finding against Kraken"
{
uint64_t x;
0:rax=0xffffffffffffffff;
}
 P0           | P1           ;
 movq %rax,(x) | movq (x),%rbx ;
exists (not (1:rbx=0 \/ 1:rbx=0xffffffffffffffff))
EOF
$KIT_WRAP ./Split8+movs.exe -q $LITMUSOPTS || echo "KIT: Split8+movs.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/Split8+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 Split8+2W
"two 8-byte stores to a location that straddles a cache line (x at byte 60): the final value is one of the two stores in Kraken; halves of both would be a finding"
{
uint64_t x;
0:rax=0x1111111111111111; 1:rax=0x2222222222222222;
}
 P0           | P1           ;
 movq %rax,(x) | movq %rax,(x) ;
locations [x;]
exists (not (x=0x1111111111111111 \/ x=0x2222222222222222))
EOF
$KIT_WRAP ./Split8+2W.exe -q $LITMUSOPTS || echo "KIT: Split8+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/Split8+cmpxchg+mov.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 Split8+cmpxchg+mov
"locked 8-byte cmpxchg 0 -> all ones on a location that straddles a cache line (a split lock; x at byte 60), plain 8-byte load: a torn value is a finding. split_lock_detect may stop the writer with SIGBUS"
{
uint64_t x;
0:rax=0; 0:rbx=0xffffffffffffffff;
}
 P0                       | P1           ;
 lock cmpxchgq %rbx,(x)   | movq (x),%rcx ;
exists (not (1:rcx=0 \/ 1:rcx=0xffffffffffffffff))
EOF
$KIT_WRAP ./Split8+cmpxchg+mov.exe -q $LITMUSOPTS || echo "KIT: Split8+cmpxchg+mov.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/Split8+xchg+mov.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 Split8+xchg+mov
"xchg (implicitly locked) of all ones into a location that straddles a cache line (a split lock; x at byte 60), plain 8-byte load: a torn value is a finding. split_lock_detect may stop the writer with SIGBUS"
{
uint64_t x;
0:rax=0xffffffffffffffff;
}
 P0             | P1           ;
 xchgq %rax,(x) | movq (x),%rcx ;
exists (not (1:rcx=0 \/ 1:rcx=0xffffffffffffffff))
EOF
$KIT_WRAP ./Split8+xchg+mov.exe -q $LITMUSOPTS || echo "KIT: Split8+xchg+mov.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/U8o1+movs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 U8o1+movs
"8-byte store and load of a location at byte 1 of its cache line (unaligned, within one line: atomic per the SDM, Vol. 3A 11.1.1): a torn value (neither 0 nor all ones) would be a finding"
{
uint64_t x;
0:rax=0xffffffffffffffff;
}
 P0              | P1              ;
 movq %rax,(x) | movq (x),%rbx ;
exists (not (1:rbx=0 \/ 1:rbx=0xffffffffffffffff))
EOF
$KIT_WRAP ./U8o1+movs.exe -q $LITMUSOPTS || echo "KIT: U8o1+movs.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/U8o1+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 U8o1+2W
"two 8-byte stores to a location at byte 1 of its cache line (unaligned, within one line: atomic per the SDM, Vol. 3A 11.1.1): the final value is one of the two stores, unless the stores tear"
{
uint64_t x;
0:rax=0x1111111111111111; 1:rax=0x2222222222222222;
}
 P0              | P1              ;
 movq %rax,(x) | movq %rax,(x) ;
locations [x;]
exists (not (x=0x1111111111111111 \/ x=0x2222222222222222))
EOF
$KIT_WRAP ./U8o1+2W.exe -q $LITMUSOPTS || echo "KIT: U8o1+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/U8o4+movs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 U8o4+movs
"8-byte store and load of a location at byte 4 of its cache line (unaligned, within one line: atomic per the SDM, Vol. 3A 11.1.1): a torn value (neither 0 nor all ones) would be a finding"
{
uint64_t x;
0:rax=0xffffffffffffffff;
}
 P0              | P1              ;
 movq %rax,(x) | movq (x),%rbx ;
exists (not (1:rbx=0 \/ 1:rbx=0xffffffffffffffff))
EOF
$KIT_WRAP ./U8o4+movs.exe -q $LITMUSOPTS || echo "KIT: U8o4+movs.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/U8o4+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 U8o4+2W
"two 8-byte stores to a location at byte 4 of its cache line (unaligned, within one line: atomic per the SDM, Vol. 3A 11.1.1): the final value is one of the two stores, unless the stores tear"
{
uint64_t x;
0:rax=0x1111111111111111; 1:rax=0x2222222222222222;
}
 P0              | P1              ;
 movq %rax,(x) | movq %rax,(x) ;
locations [x;]
exists (not (x=0x1111111111111111 \/ x=0x2222222222222222))
EOF
$KIT_WRAP ./U8o4+2W.exe -q $LITMUSOPTS || echo "KIT: U8o4+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/U4o2+movs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 U4o2+movs
"4-byte store and load of a location at byte 2 of its cache line (unaligned, within one line: atomic per the SDM, Vol. 3A 11.1.1): a torn value (neither 0 nor all ones) would be a finding"
{
uint32_t x;
0:rax=0xffffffff;
}
 P0              | P1              ;
 movl %eax,(x) | movl (x),%ebx ;
exists (not (1:rbx=0 \/ 1:rbx=0xffffffff))
EOF
$KIT_WRAP ./U4o2+movs.exe -q $LITMUSOPTS || echo "KIT: U4o2+movs.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/U4o2+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 U4o2+2W
"two 4-byte stores to a location at byte 2 of its cache line (unaligned, within one line: atomic per the SDM, Vol. 3A 11.1.1): the final value is one of the two stores, unless the stores tear"
{
uint32_t x;
0:rax=0x11111111; 1:rax=0x22222222;
}
 P0              | P1              ;
 movl %eax,(x) | movl %eax,(x) ;
locations [x;]
exists (not (x=0x11111111 \/ x=0x22222222))
EOF
$KIT_WRAP ./U4o2+2W.exe -q $LITMUSOPTS || echo "KIT: U4o2+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/U2o1+movs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 U2o1+movs
"2-byte store and load of a location at byte 1 of its cache line (unaligned, within one line: atomic per the SDM, Vol. 3A 11.1.1): a torn value (neither 0 nor all ones) would be a finding"
{
uint16_t x;
0:rax=0xffff;
}
 P0              | P1              ;
 movw %ax,(x) | movw (x),%bx ;
exists (not (1:rbx=0 \/ 1:rbx=0xffff))
EOF
$KIT_WRAP ./U2o1+movs.exe -q $LITMUSOPTS || echo "KIT: U2o1+movs.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/U2o1+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 U2o1+2W
"two 2-byte stores to a location at byte 1 of its cache line (unaligned, within one line: atomic per the SDM, Vol. 3A 11.1.1): the final value is one of the two stores, unless the stores tear"
{
uint16_t x;
0:rax=0x1111; 1:rax=0x2222;
}
 P0              | P1              ;
 movw %ax,(x) | movw %ax,(x) ;
locations [x;]
exists (not (x=0x1111 \/ x=0x2222))
EOF
$KIT_WRAP ./U2o1+2W.exe -q $LITMUSOPTS || echo "KIT: U2o1+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/Page8+movs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 Page8+movs
"8-byte store and load of a location at byte 4092 of a 4 KiB page (it straddles two pages and two cache lines; Kraken makes the access one event): a torn value (neither 0 nor all ones) would be a finding"
{
uint64_t x;
0:rax=0xffffffffffffffff;
}
 P0              | P1              ;
 movq %rax,(x) | movq (x),%rbx ;
exists (not (1:rbx=0 \/ 1:rbx=0xffffffffffffffff))
EOF
$KIT_WRAP ./Page8+movs.exe -q $LITMUSOPTS || echo "KIT: Page8+movs.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for split/Page8+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 Page8+2W
"two 8-byte stores to a location at byte 4092 of a 4 KiB page (it straddles two pages and two cache lines; Kraken makes the access one event): the final value is one of the two stores, unless the stores tear"
{
uint64_t x;
0:rax=0x1111111111111111; 1:rax=0x2222222222222222;
}
 P0              | P1              ;
 movq %rax,(x) | movq %rax,(x) ;
locations [x;]
exists (not (x=0x1111111111111111 \/ x=0x2222222222222222))
EOF
$KIT_WRAP ./Page8+2W.exe -q $LITMUSOPTS || echo "KIT: Page8+2W.exe exit status $?"
date
