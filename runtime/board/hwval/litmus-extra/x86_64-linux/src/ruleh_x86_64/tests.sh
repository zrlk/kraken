#!/bin/sh
# litmus7-style driver: ./tests.sh [options for every test]
LITMUSOPTS="${@:-$LITMUSOPTS}"
date
# CPU flags a test needs (a test is skipped, and says so, if one is absent)
kit_flags=" $(awk -F: '/^flags/ {print $2; exit}' /proc/cpuinfo) "
kit_has() { case "$kit_flags" in *" $1 "*) return 0;; *) return 1;; esac; }

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-x86/H-x86-L4o2+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 H-x86-L4o2+2W
"two xchg (locked), 4 bytes at byte 2 of a line; the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:rsi=x; 1:rsi=x; 0:rax=0x11111111; 1:rax=0x22222222;
}
 P0                 | P1                 ;
 xchgl %eax,2(%rsi) | xchgl %eax,2(%rsi) ;
exists (not ((0:rax=0 /\ 1:rax=0x11111111) \/ (0:rax=0x22222222 /\ 1:rax=0)))
EOF
$KIT_WRAP ./H-x86-L4o2+2W.exe -q $LITMUSOPTS || echo "KIT: H-x86-L4o2+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-x86/H-x86-L4o2+cmpxchg+xadd.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 H-x86-L4o2+cmpxchg+xadd
"lock cmpxchg 0 -> all ones and lock xadd of 0, 4 bytes at byte 2 of a line; the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:rsi=x; 1:rsi=x; 0:rax=0; 0:rbx=0xffffffff; 1:rcx=0;
}
 P0                         | P1                      ;
 lock cmpxchgl %ebx,2(%rsi) | lock xaddl %ecx,2(%rsi) ;
exists (not (1:rcx=0 \/ 1:rcx=0xffffffff))
EOF
$KIT_WRAP ./H-x86-L4o2+cmpxchg+xadd.exe -q $LITMUSOPTS || echo "KIT: H-x86-L4o2+cmpxchg+xadd.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-x86/H-x86-L8o4+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 H-x86-L8o4+2W
"two lock cmpxchg 0 -> value, 8 bytes at byte 4 of a line (inside the line); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:rsi=x; 1:rsi=x; 0:rax=0; 0:rbx=0x1111111111111111; 1:rax=0; 1:rbx=0x2222222222222222;
}
 P0                         | P1                         ;
 lock cmpxchgq %rbx,4(%rsi) | lock cmpxchgq %rbx,4(%rsi) ;
exists (not ((0:rax=0 /\ 1:rax=0x1111111111111111) \/ (0:rax=0x2222222222222222 /\ 1:rax=0)))
EOF
$KIT_WRAP ./H-x86-L8o4+2W.exe -q $LITMUSOPTS || echo "KIT: H-x86-L8o4+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-x86/H-x86-L8o4+xchg+xadd.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 H-x86-L8o4+xchg+xadd
"xchg (locked) of all ones and lock xadd of 0, 8 bytes at byte 4 of a line (inside the line); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:rsi=x; 1:rsi=x; 0:rax=0xffffffffffffffff; 1:rcx=0;
}
 P0                 | P1                      ;
 xchgq %rax,4(%rsi) | lock xaddq %rcx,4(%rsi) ;
exists (not (1:rcx=0 \/ 1:rcx=0xffffffffffffffff))
EOF
$KIT_WRAP ./H-x86-L8o4+xchg+xadd.exe -q $LITMUSOPTS || echo "KIT: H-x86-L8o4+xchg+xadd.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-x86/H-x86-L8o60+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 H-x86-L8o60+2W
"two lock xadd, 8 bytes at byte 60 (a split lock across two lines; split_lock_detect may send SIGBUS); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:rsi=x; 1:rsi=x; 0:rcx=0x1111111111111111; 1:rcx=0x2222222222222222;
}
 P0                       | P1                       ;
 lock xaddq %rcx,60(%rsi) | lock xaddq %rcx,60(%rsi) ;
exists (not ((0:rcx=0 /\ 1:rcx=0x1111111111111111) \/ (0:rcx=0x2222222222222222 /\ 1:rcx=0)))
EOF
$KIT_WRAP ./H-x86-L8o60+2W.exe -q $LITMUSOPTS || echo "KIT: H-x86-L8o60+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-x86/H-x86-U4o6+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 H-x86-U4o6+2W
"two plain 4-byte stores at byte 6 of a line (crosses a quadword inside a line), each read back; the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:rsi=x; 1:rsi=x; 0:rax=0x11111111; 1:rax=0x22222222;
}
 P0                | P1                ;
 movl %eax,6(%rsi) | movl %eax,6(%rsi) ;
 movl 6(%rsi),%ebx | movl 6(%rsi),%ebx ;
exists (not ((0:rbx=0x11111111 \/ 0:rbx=0x22222222) /\ (1:rbx=0x11111111 \/ 1:rbx=0x22222222)))
EOF
$KIT_WRAP ./H-x86-U4o6+2W.exe -q $LITMUSOPTS || echo "KIT: H-x86-U4o6+2W.exe exit status $?"

cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for ruleh-x86/H-x86-U4o6+movs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
X86_64 H-x86-U4o6+movs
"plain 4-byte store and load at byte 6 of a line (crosses a quadword inside a line); the outcomes of one event each are listed in the condition; a torn value satisfies it"
{
uint64_t z;
0:rsi=x; 1:rsi=x; 0:rax=0xffffffff;
}
 P0                | P1                ;
 movl %eax,6(%rsi) | movl 6(%rsi),%ebx ;
exists (not (1:rbx=0 \/ 1:rbx=0xffffffff))
EOF
$KIT_WRAP ./H-x86-U4o6+movs.exe -q $LITMUSOPTS || echo "KIT: H-x86-U4o6+movs.exe exit status $?"
date
