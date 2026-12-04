// LDUMIN in every ordering (none, A, L, AL) and size (X, W, H, B): memory gets
// old OP Rs at the access size, Rt receives the zero-extended old value. The
// operand registers rotate (x2, x22, x23, x24) and memory carries over, so each
// form starts from the previous result. Then the no-return forms (Rt = XZR/WZR)
// (the STUMIN aliases are not accepted by Kraken's parser; the LD form with
// XZR/WZR is the same instruction encoding).
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
ldumin x2, x3, [sp]
ldumina x22, x4, [sp]
lduminl x23, x5, [sp]
lduminal x24, x6, [sp]
ldumin w2, w7, [sp]
ldumina w22, w8, [sp]
lduminl w23, w9, [sp]
lduminal w24, w10, [sp]
lduminh w2, w11, [sp]
lduminah w22, w12, [sp]
lduminlh w23, w13, [sp]
lduminalh w24, w14, [sp]
lduminb w2, w15, [sp]
lduminab w22, w16, [sp]
lduminlb w23, w17, [sp]
lduminalb w24, w18, [sp]
ldr x19, [sp]
lduminal x22, xzr, [sp]
ldumina w23, wzr, [sp]
lduminlh w24, wzr, [sp]
lduminb w2, wzr, [sp]
ldr x20, [sp]
add sp, sp, #16
