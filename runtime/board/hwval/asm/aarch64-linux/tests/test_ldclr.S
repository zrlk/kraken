// LDCLR in every ordering (none, A, L, AL) and size (X, W, H, B): memory gets
// old OP Rs at the access size, Rt receives the zero-extended old value. The
// operand registers rotate (x2, x22, x23, x24) and memory carries over, so each
// form starts from the previous result. Then the no-return forms (Rt = XZR/WZR)
// and the STCLR/STCLRL aliases.
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
ldclr x2, x3, [sp]
ldclra x22, x4, [sp]
ldclrl x23, x5, [sp]
ldclral x24, x6, [sp]
ldclr w2, w7, [sp]
ldclra w22, w8, [sp]
ldclrl w23, w9, [sp]
ldclral w24, w10, [sp]
ldclrh w2, w11, [sp]
ldclrah w22, w12, [sp]
ldclrlh w23, w13, [sp]
ldclralh w24, w14, [sp]
ldclrb w2, w15, [sp]
ldclrab w22, w16, [sp]
ldclrlb w23, w17, [sp]
ldclralb w24, w18, [sp]
ldr x19, [sp]
ldclral x22, xzr, [sp]
ldclra w23, wzr, [sp]
ldclrlh w24, wzr, [sp]
ldclrb w2, wzr, [sp]
ldr x20, [sp]
stclr x23, [sp]
stclrl x24, [sp]
stclr w2, [sp]
stclrl w22, [sp]
stclrh w23, [sp]
stclrlh w24, [sp]
stclrb w2, [sp]
stclrlb w22, [sp]
ldr x21, [sp]
add sp, sp, #16
