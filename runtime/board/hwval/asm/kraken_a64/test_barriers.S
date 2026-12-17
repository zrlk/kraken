// DMB/DSB with every option Kraken parses, and ISB: no architectural effect on a
// single thread. Values flow through memory and registers across each barrier.
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
dmb sy
ldr x2, [sp]
add x2, x2, x3
str x2, [sp]
dmb ish
ldr x2, [sp]
add x2, x2, x4
str x2, [sp]
dmb ishld
ldr x2, [sp]
add x2, x2, x5
str x2, [sp]
dmb ishst
ldr x2, [sp]
add x2, x2, x6
str x2, [sp]
dmb osh
ldr x2, [sp]
add x2, x2, x7
str x2, [sp]
dmb oshld
ldr x2, [sp]
add x2, x2, x8
str x2, [sp]
dmb oshst
ldr x2, [sp]
add x2, x2, x9
str x2, [sp]
dmb nsh
ldr x2, [sp]
add x2, x2, x10
str x2, [sp]
dmb nshld
ldr x2, [sp]
add x2, x2, x11
str x2, [sp]
dmb nshst
ldr x2, [sp]
add x2, x2, x12
str x2, [sp]
dmb ld
ldr x2, [sp]
add x2, x2, x13
str x2, [sp]
dmb st
ldr x2, [sp]
add x2, x2, x14
str x2, [sp]
dsb sy
ldr x2, [sp]
eor x2, x2, x3
str x2, [sp]
dsb ish
ldr x2, [sp]
eor x2, x2, x4
str x2, [sp]
dsb ishld
ldr x2, [sp]
eor x2, x2, x5
str x2, [sp]
dsb ishst
ldr x2, [sp]
eor x2, x2, x6
str x2, [sp]
dsb osh
ldr x2, [sp]
eor x2, x2, x7
str x2, [sp]
dsb oshld
ldr x2, [sp]
eor x2, x2, x8
str x2, [sp]
dsb oshst
ldr x2, [sp]
eor x2, x2, x9
str x2, [sp]
dsb nsh
ldr x2, [sp]
eor x2, x2, x10
str x2, [sp]
dsb nshld
ldr x2, [sp]
eor x2, x2, x11
str x2, [sp]
dsb nshst
ldr x2, [sp]
eor x2, x2, x12
str x2, [sp]
dsb ld
ldr x2, [sp]
eor x2, x2, x13
str x2, [sp]
dsb st
ldr x2, [sp]
eor x2, x2, x14
str x2, [sp]
isb
ldr x15, [sp]
add sp, sp, #16
