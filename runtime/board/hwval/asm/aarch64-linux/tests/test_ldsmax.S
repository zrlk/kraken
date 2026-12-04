// LDSMAX in every ordering (none, A, L, AL) and size (X, W, H, B): memory gets
// old OP Rs at the access size, Rt receives the zero-extended old value. The
// operand registers rotate (x2, x22, x23, x24) and memory carries over, so each
// form starts from the previous result. Then the no-return forms (Rt = XZR/WZR)
// (the STSMAX aliases are not accepted by Kraken's parser; the LD form with
// XZR/WZR is the same instruction encoding).
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
ldsmax x2, x3, [sp]
ldsmaxa x22, x4, [sp]
ldsmaxl x23, x5, [sp]
ldsmaxal x24, x6, [sp]
ldsmax w2, w7, [sp]
ldsmaxa w22, w8, [sp]
ldsmaxl w23, w9, [sp]
ldsmaxal w24, w10, [sp]
ldsmaxh w2, w11, [sp]
ldsmaxah w22, w12, [sp]
ldsmaxlh w23, w13, [sp]
ldsmaxalh w24, w14, [sp]
ldsmaxb w2, w15, [sp]
ldsmaxab w22, w16, [sp]
ldsmaxlb w23, w17, [sp]
ldsmaxalb w24, w18, [sp]
ldr x19, [sp]
ldsmaxal x22, xzr, [sp]
ldsmaxa w23, wzr, [sp]
ldsmaxlh w24, wzr, [sp]
ldsmaxb w2, wzr, [sp]
ldr x20, [sp]
add sp, sp, #16
