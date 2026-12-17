// LDSMIN in every ordering (none, A, L, AL) and size (X, W, H, B): memory gets
// old OP Rs at the access size, Rt receives the zero-extended old value. The
// operand registers rotate (x2, x22, x23, x24) and memory carries over, so each
// form starts from the previous result. Then the no-return forms (Rt = XZR/WZR)
// (the STSMIN aliases are not accepted by Kraken's parser; the LD form with
// XZR/WZR is the same instruction encoding).
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
ldsmin x2, x3, [sp]
ldsmina x22, x4, [sp]
ldsminl x23, x5, [sp]
ldsminal x24, x6, [sp]
ldsmin w2, w7, [sp]
ldsmina w22, w8, [sp]
ldsminl w23, w9, [sp]
ldsminal w24, w10, [sp]
ldsminh w2, w11, [sp]
ldsminah w22, w12, [sp]
ldsminlh w23, w13, [sp]
ldsminalh w24, w14, [sp]
ldsminb w2, w15, [sp]
ldsminab w22, w16, [sp]
ldsminlb w23, w17, [sp]
ldsminalb w24, w18, [sp]
ldr x19, [sp]
ldsminal x22, xzr, [sp]
ldsmina w23, wzr, [sp]
ldsminlh w24, wzr, [sp]
ldsminb w2, wzr, [sp]
ldr x20, [sp]
add sp, sp, #16
