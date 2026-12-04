# A non-zero %fs base, set with arch_prctl(ARCH_SET_FS): a %fs: operand
# addresses fsBase plus the operand's address. The base is rsp - 64k (k = 1
# or 2 from rbx), held in r12; the %fs: operands use an index register or an
# absolute displacement only, so the twin that Kraken runs addresses the same
# bytes: compare_breadth.py rewrites 'syscall' to 'xorl %eax, %eax'
# (arch_prctl returns 0), '%fs:D(,X,S)' to 'D(%r12,X,S)' and '%fs:D' to
# 'D(%r12)'. Native only: Kraken's sequential runner has no system calls
# and no initial fsBase. rcx and r11 (syscall's return address and saved
# flags) are cleared; r12 (an address) ends as a copy of r13 (mov keeps
# the flags of the last cmp).

movq %rbx, %r13
andq $1, %r13
addq $1, %r13
shlq $6, %r13
movq %rsp, %r12
subq %r13, %r12
movl $158, %eax
movl $0x1002, %edi
movq %r12, %rsi
syscall
xorl %ecx, %ecx
xorl %r11d, %r11d
movq %rdx, %fs:-8(,%r13,1)
movq %r8, %fs:-16(,%r13,1)
movl %r9d, %fs:-12(,%r13,1)
movb %r10b, %fs:-1(,%r13,1)
movq %rbp, %fs:0
movq %fs:-16(,%r13,1), %r14
movq %fs:-8(,%r13,1), %r15
movw %fs:-11(,%r13,1), %bp
movq %fs:0, %rax
movq -8(%rsp), %rdi
movq -16(%rsp), %rsi
movq (%r12), %rdx
cmpq %fs:-16(,%r13,1), %r15
movq %r13, %r12
