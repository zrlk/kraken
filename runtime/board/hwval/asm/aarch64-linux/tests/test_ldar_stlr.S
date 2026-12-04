// Acquire loads and release stores in every size (X, W, H, B): STLR writes the
// low bits of the register, LDAR/LDAPR zero-extend into the W/X destination.
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #32
str x1, [sp]
str x1, [sp, #8]
stlr x2, [sp]
ldar x3, [sp]
ldapr x4, [sp]
stlr w5, [sp]
ldar w6, [sp]
ldapr w7, [sp]
ldr x8, [sp]
stlrh w9, [sp]
ldarh w10, [sp]
ldaprh w11, [sp]
ldr x12, [sp]
stlrb w13, [sp]
ldarb w14, [sp]
ldaprb w15, [sp]
ldr x16, [sp]
// a base register other than SP, 8 bytes up
add x27, sp, #8
stlrh w17, [x27]
ldar x18, [x27]
ldaprb w19, [x27]
ldarh w20, [x27]
stlr w21, [x27]
ldapr x22, [x27]
// XZR/WZR: a release store of zero, an acquire load discarded
stlrb wzr, [sp]
ldar xzr, [sp]
ldapr wzr, [sp]
ldr x23, [sp]
stlr xzr, [x27]
ldr x24, [sp, #8]
add sp, sp, #32
// x27 held a stack address, which differs between native and Kraken
mov x27, xzr
