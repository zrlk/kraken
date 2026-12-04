# lock xadd (and plain xadd) at 64, 32, 16 and 8 bits with operands from the
# input registers: memory gets the sum, the register the old value; the 16-
# and 8-bit forms also at an odd offset, and one register/register xadd.
# The flags of the earlier instructions are kept with setb/setz/setl (CF,
# ZF, SF^OF) in 64 bytes below the stack pointer and folded into r15
# (byte j of the k-th quadword is bit 8j+k); the last instruction's flags
# (all six) are compared directly.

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
lock xaddq %rbx, -8(%rsp)
setb -128(%rsp)
setz -127(%rsp)
setl -126(%rsp)
lock xaddq %rcx, -8(%rsp)
setb -125(%rsp)
setz -124(%rsp)
setl -123(%rsp)
movl %edx, -16(%rsp)
lock xaddl %esi, -16(%rsp)
setb -122(%rsp)
setz -121(%rsp)
setl -120(%rsp)
xaddl %edi, -16(%rsp)
setb -119(%rsp)
setz -118(%rsp)
setl -117(%rsp)
movw %bp, -24(%rsp)
lock xaddw %r8w, -24(%rsp)
setb -116(%rsp)
setz -115(%rsp)
setl -114(%rsp)
lock xaddw %r9w, -23(%rsp)
setb -113(%rsp)
setz -112(%rsp)
setl -111(%rsp)
movb %r10b, -32(%rsp)
lock xaddb %r11b, -32(%rsp)
setb -110(%rsp)
setz -109(%rsp)
setl -108(%rsp)
lock xaddb %r12b, -31(%rsp)
setb -107(%rsp)
setz -106(%rsp)
setl -105(%rsp)
xaddq %r13, %r14
setb -104(%rsp)
setz -103(%rsp)
setl -102(%rsp)
movq -16(%rsp), %rdx
movq -24(%rsp), %rbp
movq -32(%rsp), %r10
movq -72(%rsp), %r15
rolq $1, %r15
xorq -80(%rsp), %r15
rolq $1, %r15
xorq -88(%rsp), %r15
rolq $1, %r15
xorq -96(%rsp), %r15
rolq $1, %r15
xorq -104(%rsp), %r15
rolq $1, %r15
xorq -112(%rsp), %r15
rolq $1, %r15
xorq -120(%rsp), %r15
rolq $1, %r15
xorq -128(%rsp), %r15
lock xaddq %rdx, -8(%rsp)
movq -8(%rsp), %rax
