// LDADD in every ordering (none, A, L, AL) and size (X, W, H, B): memory gets
// old OP Rs at the access size, Rt receives the zero-extended old value. The
// operand registers rotate (x2, x22, x23, x24) and memory carries over, so each
// form starts from the previous result. Then the no-return forms (Rt = XZR/WZR)
// and the STADD/STADDL aliases.
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
ldadd x2, x3, [sp]
ldadda x22, x4, [sp]
ldaddl x23, x5, [sp]
ldaddal x24, x6, [sp]
ldadd w2, w7, [sp]
ldadda w22, w8, [sp]
ldaddl w23, w9, [sp]
ldaddal w24, w10, [sp]
ldaddh w2, w11, [sp]
ldaddah w22, w12, [sp]
ldaddlh w23, w13, [sp]
ldaddalh w24, w14, [sp]
ldaddb w2, w15, [sp]
ldaddab w22, w16, [sp]
ldaddlb w23, w17, [sp]
ldaddalb w24, w18, [sp]
ldr x19, [sp]
ldaddal x22, xzr, [sp]
ldadda w23, wzr, [sp]
ldaddlh w24, wzr, [sp]
ldaddb w2, wzr, [sp]
ldr x20, [sp]
stadd x23, [sp]
staddl x24, [sp]
stadd w2, [sp]
staddl w22, [sp]
staddh w23, [sp]
staddlh w24, [sp]
staddb w2, [sp]
staddlb w22, [sp]
ldr x21, [sp]
add sp, sp, #16
