# mfence, lfence and sfence between locked and plain memory operations on
# values from the input registers: no architectural effect on one thread.

movq $0, -128(%rsp)
movq $0, -120(%rsp)
movq $0, -112(%rsp)
movq $0, -104(%rsp)
movq $0, -96(%rsp)
movq $0, -88(%rsp)
movq $0, -80(%rsp)
movq $0, -72(%rsp)
movq $0, -64(%rsp)
movq $0, -56(%rsp)
movq $0, -48(%rsp)
movq $0, -40(%rsp)
movq $0, -32(%rsp)
movq $0, -24(%rsp)
movq $0, -16(%rsp)
movq $0, -8(%rsp)
movq %rax, -8(%rsp)
mfence
lock xaddq %rbx, -8(%rsp)
lfence
movq -8(%rsp), %rcx
sfence
addq %rdx, %rcx
movq %rcx, -16(%rsp)
mfence
xchgq %rsi, -16(%rsp)
lfence
lock cmpxchgq %rdi, -8(%rsp)
sfence
movl %ebp, -12(%rsp)
mfence
movq -16(%rsp), %r8
lfence
lock addq %r9, -8(%rsp)
mfence
movq -8(%rsp), %r10
