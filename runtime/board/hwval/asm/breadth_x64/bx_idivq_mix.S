# Undefined flags: cf, pf, af, zf, sf, of
# idivq with the input registers: rdx:rax / rcx, where rdx is first ANDed with
# rbx and rsi; a quotient outside the signed 64-bit range or a zero divisor
# is a divide error (#DE), a fault on both sides.

andq %rbx, %rdx
andq %rsi, %rdx
idivq %rcx
