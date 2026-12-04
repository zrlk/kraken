# Undefined flags: of, sf, af, pf
# tzcnt of a zero source with a nonzero value already in the destination (scc's
# ctz is tzcntq %rax, %rax). With BMI1, TZCNT writes the operand size (64, 32,
# 16: the 32-bit form clears the upper half, the 16-bit form merges) and sets CF,
# clears ZF. A CPU without BMI1 decodes the same bytes (F3 0F BC) as BSF, which
# leaves the destination unchanged for a zero source and sets ZF: rbx, rdx, rsi
# and rax would keep their sentinels and the CF/ZF comparison would fail.

movabsq $0x1234567890abcdef, %rbx
xorl %ecx, %ecx
tzcntq %rcx, %rbx

movabsq $0xfedcba9876543210, %rdx
tzcntl %ecx, %edx

movq $-1, %rsi
tzcntw %cx, %si

movq $0, -8(%rsp)
movq $0x77, %rdi
tzcntq -8(%rsp), %rdi

# the scc form: source and destination the same register (BSF would leave 0)
xorl %eax, %eax
tzcntq %rax, %rax
