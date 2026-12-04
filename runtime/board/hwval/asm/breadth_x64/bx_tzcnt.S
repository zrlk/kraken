# Undefined flags: of, sf, af, pf
# tzcnt at 64, 32 and 16 bits, register and memory sources, on input values
# and on ANDs of two of them (so that zero and sparse sources occur). tzcnt
# defines CF (source zero) and ZF (result zero); the other flags are
# undefined. The earlier CF/ZF are kept with setb/setz below the stack
# pointer and folded into rax (byte j of the k-th quadword is bit 8j+k).
# Without BMI1 the CPU executes bsf instead.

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
tzcntq %rax, %r8
setb -128(%rsp)
setz -127(%rsp)
movq %rbx, %r9
andq %rcx, %r9
tzcntq %r9, %r9
setb -126(%rsp)
setz -125(%rsp)
tzcntl %edx, %r10d
setb -124(%rsp)
setz -123(%rsp)
movl %esi, %r11d
andl %edi, %r11d
tzcntl %r11d, %r11d
setb -122(%rsp)
setz -121(%rsp)
tzcntw %bp, %r12w
setb -120(%rsp)
setz -119(%rsp)
movq %rcx, -8(%rsp)
tzcntq -8(%rsp), %r13
setb -118(%rsp)
setz -117(%rsp)
movw %dx, -16(%rsp)
andw %si, -16(%rsp)
tzcntw -16(%rsp), %r14w
setb -116(%rsp)
setz -115(%rsp)
movl %edi, -24(%rsp)
tzcntl -24(%rsp), %ecx
setb -114(%rsp)
setz -113(%rsp)
movq -72(%rsp), %rax
rolq $1, %rax
xorq -80(%rsp), %rax
rolq $1, %rax
xorq -88(%rsp), %rax
rolq $1, %rax
xorq -96(%rsp), %rax
rolq $1, %rax
xorq -104(%rsp), %rax
rolq $1, %rax
xorq -112(%rsp), %rax
rolq $1, %rax
xorq -120(%rsp), %rax
rolq $1, %rax
xorq -128(%rsp), %rax
andq %rbx, %rdi
tzcntq %rdi, %r15
