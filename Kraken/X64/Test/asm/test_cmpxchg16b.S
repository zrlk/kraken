# Test: cmpxchg16b, without lock, both outcomes, on a 16-byte aligned slot.
# Only ZF changes among the flags.

# The stack is 256-byte aligned, so the 32 bytes below are 16-byte aligned.
subq $0x20, %rsp
movq $1, 0(%rsp)
movq $2, 8(%rsp)
movq $5, 16(%rsp)
movq $6, 24(%rsp)

# Equal, unlocked.
movq $5, %rax
movq $6, %rdx
movq $9, %rbx
movq $10, %rcx
cmpxchg16b 16(%rsp)
movq 16(%rsp), %r12             # 9
movq 24(%rsp), %r13             # 10

# Unequal, unlocked: ends with ZF clear.
movq $0, %rax
cmpxchg16b 16(%rsp)             # rax = 9, rdx = 10
movq 16(%rsp), %r14             # 9
movq 24(%rsp), %r15             # 10
