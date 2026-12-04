// Narrow stores (STRB, STRH, STLRB, STLRH), narrow atomics (SWPALB, SWPALH,
// LDADDALB, LDADDALH) and narrow acquire loads at offsets from the input
// registers inside a 32-byte block preloaded with input values, with DSB LD
// and DMB ISH between them; the block is read back whole. The byte offset is
// 0..15 and the halfword offset even (0..14), so no access crosses a 16-byte
// boundary. NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the
// end (no flags are masked). x26 and x27 hold stack addresses and are cleared.
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #32
stp x1, x2, [sp]
stp x3, x4, [sp, #16]
and x5, x5, #15
and x6, x6, #14
add x26, sp, x5
add x27, sp, x6
strb w7, [x26]
strh w8, [x27]
dsb ld
ldrb w13, [x27]
stlrb w9, [x26]
ldrh w25, [x27]
stlrh w10, [x27]
dmb ish
ldp x14, x15, [sp]
swpalb w11, w16, [x26]
swpalh w12, w17, [x27]
dsb ld
ldaddalb w18, w19, [x26]
ldaddalh w20, w21, [x27]
ldarb w23, [x26]
ldarh w24, [x27]
dsb ld
strb w22, [sp, #16]
strh w29, [sp, #30]
ldp x1, x2, [sp]
ldp x3, x4, [sp, #16]
mov x26, xzr
mov x27, xzr
add sp, sp, #32
