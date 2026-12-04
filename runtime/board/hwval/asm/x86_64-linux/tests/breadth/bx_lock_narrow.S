# The 8- and 16-bit locked read-modify-writes with operands from the input
# registers: lock add (register and immediate), lock xadd, lock cmpxchg (a
# random comparand, usually failing, then the same again, which succeeds
# because the failure loaded the comparand), and xchg, at even and odd
# offsets of one quadword.
# The flags of the earlier instructions are kept with setb/setz/setl (CF,
# ZF, SF^OF) in 64 bytes below the stack pointer and folded into rbx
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
lock addb %bl, -8(%rsp)
setb -128(%rsp)
setz -127(%rsp)
setl -126(%rsp)
lock addb %cl, -5(%rsp)
setb -125(%rsp)
setz -124(%rsp)
setl -123(%rsp)
lock addw %dx, -8(%rsp)
setb -122(%rsp)
setz -121(%rsp)
setl -120(%rsp)
lock addw %si, -3(%rsp)
setb -119(%rsp)
setz -118(%rsp)
setl -117(%rsp)
lock addb $0x81, -6(%rsp)
setb -116(%rsp)
setz -115(%rsp)
setl -114(%rsp)
lock addw $0x7ff1, -2(%rsp)
setb -113(%rsp)
setz -112(%rsp)
setl -111(%rsp)
lock xaddb %dil, -7(%rsp)
setb -110(%rsp)
setz -109(%rsp)
setl -108(%rsp)
lock xaddw %bp, -6(%rsp)
setb -107(%rsp)
setz -106(%rsp)
setl -105(%rsp)
movl %r8d, %eax
lock cmpxchgb %r9b, -8(%rsp)
setb -104(%rsp)
setz -103(%rsp)
setl -102(%rsp)
lock cmpxchgb %r10b, -8(%rsp)
setb -101(%rsp)
setz -100(%rsp)
setl -99(%rsp)
shrq $16, %rax
lock cmpxchgw %r11w, -4(%rsp)
setb -98(%rsp)
setz -97(%rsp)
setl -96(%rsp)
lock cmpxchgw %r12w, -4(%rsp)
setb -95(%rsp)
setz -94(%rsp)
setl -93(%rsp)
lock cmpxchgw %r12w, -3(%rsp)
setb -92(%rsp)
setz -91(%rsp)
setl -90(%rsp)
xchgb %r13b, -2(%rsp)
xchgw -6(%rsp), %r14w
movq -72(%rsp), %rbx
rolq $1, %rbx
xorq -80(%rsp), %rbx
rolq $1, %rbx
xorq -88(%rsp), %rbx
rolq $1, %rbx
xorq -96(%rsp), %rbx
rolq $1, %rbx
xorq -104(%rsp), %rbx
rolq $1, %rbx
xorq -112(%rsp), %rbx
rolq $1, %rbx
xorq -120(%rsp), %rbx
rolq $1, %rbx
xorq -128(%rsp), %rbx
lock addb %r15b, -1(%rsp)
movq -8(%rsp), %rcx
