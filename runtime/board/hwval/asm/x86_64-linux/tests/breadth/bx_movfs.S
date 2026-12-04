# %fs:-relative moves and compares (movfs, cmpfs) at every width, with the
# %fs base at 0 (a static binary without a C library; also the model's
# initial fsBase), so each %fs: operand addresses the same bytes as the plain
# one. Values and index registers (masked to small offsets) come from the
# input registers; loads straddle earlier stores.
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
andq $7, %r8
andq $3, %r9
movq %rax, -48(%rsp)
movq %rbx, -40(%rsp)
movq %r14, -56(%rsp)
movq %fs:-48(%rsp,%r8,1), %r10
movl %ecx, %fs:-44(%rsp,%r8,1)
movw %dx, %fs:-46(%rsp,%r9,2)
movb %sil, %fs:-41(%rsp)
movq $-3, %fs:-56(%rsp,%r9,8)
movq %fs:-48(%rsp), %r11
movl %fs:-44(%rsp), %r12d
movb %fs:-41(%rsp), %r13b
movw %fs:-40(%rsp,%r8,1), %r14w
cmpq %fs:-48(%rsp), %rdi
setb -128(%rsp)
setz -127(%rsp)
setl -126(%rsp)
cmpl %edi, %fs:-44(%rsp,%r8,1)
setb -125(%rsp)
setz -124(%rsp)
setl -123(%rsp)
cmpq $0x7f, %fs:-40(%rsp)
setb -122(%rsp)
setz -121(%rsp)
setl -120(%rsp)
cmpb %bpl, %fs:-41(%rsp)
setb -119(%rsp)
setz -118(%rsp)
setl -117(%rsp)
cmpw %fs:-46(%rsp), %bp
setb -116(%rsp)
setz -115(%rsp)
setl -114(%rsp)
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
cmpq %fs:-56(%rsp,%r9,8), %r15
movq -56(%rsp), %rax
movq -40(%rsp), %rbx
movq -48(%rsp), %rcx
