# xchg at 64, 32, 16 and 8 bits with operands from the input registers:
# register/memory in both operand orders (the implicitly locked form, also
# at an odd offset), register/register, and the 32-bit forms zero-extending
# their register result. xchg leaves the flags alone; the two adds at the end
# fold the memory contents into rax/rbx and give the compared flags.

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
movq %rbx, -16(%rsp)
xchgq %rcx, -8(%rsp)
xchgq -16(%rsp), %rdx
xchgl %esi, -8(%rsp)
xchgl -12(%rsp), %edi
xchgw %bp, -6(%rsp)
xchgw -15(%rsp), %r8w
xchgb %r9b, -1(%rsp)
xchgb -9(%rsp), %r10b
xchgq %r11, %r12
xchgl %r13d, %r14d
xchgw %r15w, %ax
xchgb %bl, %r15b
addq -8(%rsp), %rax
addq -16(%rsp), %rbx
