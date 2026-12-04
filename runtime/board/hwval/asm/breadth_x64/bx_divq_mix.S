# Undefined flags: cf, pf, af, zf, sf, of
# divq with the input registers: rdx:rax / rcx, where rdx is first ANDed with
# rbx and rsi, so that about half the inputs give a quotient that fits and
# the rest a divide error (#DE: zero divisor or a quotient wider than 64
# bits), a fault on both sides.

andq %rbx, %rdx
andq %rsi, %rdx
divq %rcx
