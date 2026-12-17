// LDUMAX in every ordering (none, A, L, AL) and size (X, W, H, B): memory gets
// old OP Rs at the access size, Rt receives the zero-extended old value. The
// operand registers rotate (x2, x22, x23, x24) and memory carries over, so each
// form starts from the previous result. Then the no-return forms (Rt = XZR/WZR)
// (the STUMAX aliases are not accepted by Kraken's parser; the LD form with
// XZR/WZR is the same instruction encoding).
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
ldumax x2, x3, [sp]
ldumaxa x22, x4, [sp]
ldumaxl x23, x5, [sp]
ldumaxal x24, x6, [sp]
ldumax w2, w7, [sp]
ldumaxa w22, w8, [sp]
ldumaxl w23, w9, [sp]
ldumaxal w24, w10, [sp]
ldumaxh w2, w11, [sp]
ldumaxah w22, w12, [sp]
ldumaxlh w23, w13, [sp]
ldumaxalh w24, w14, [sp]
ldumaxb w2, w15, [sp]
ldumaxab w22, w16, [sp]
ldumaxlb w23, w17, [sp]
ldumaxalb w24, w18, [sp]
ldr x19, [sp]
ldumaxal x22, xzr, [sp]
ldumaxa w23, wzr, [sp]
ldumaxlh w24, wzr, [sp]
ldumaxb w2, wzr, [sp]
ldr x20, [sp]
add sp, sp, #16
