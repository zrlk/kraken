// LDSET in every ordering (none, A, L, AL) and size (X, W, H, B): memory gets
// old OP Rs at the access size, Rt receives the zero-extended old value. The
// operand registers rotate (x2, x22, x23, x24) and memory carries over, so each
// form starts from the previous result. Then the no-return forms (Rt = XZR/WZR)
// and the STSET/STSETL aliases.
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
ldset x2, x3, [sp]
ldseta x22, x4, [sp]
ldsetl x23, x5, [sp]
ldsetal x24, x6, [sp]
ldset w2, w7, [sp]
ldseta w22, w8, [sp]
ldsetl w23, w9, [sp]
ldsetal w24, w10, [sp]
ldseth w2, w11, [sp]
ldsetah w22, w12, [sp]
ldsetlh w23, w13, [sp]
ldsetalh w24, w14, [sp]
ldsetb w2, w15, [sp]
ldsetab w22, w16, [sp]
ldsetlb w23, w17, [sp]
ldsetalb w24, w18, [sp]
ldr x19, [sp]
ldsetal x22, xzr, [sp]
ldseta w23, wzr, [sp]
ldsetlh w24, wzr, [sp]
ldsetb w2, wzr, [sp]
ldr x20, [sp]
stset x23, [sp]
stsetl x24, [sp]
stset w2, [sp]
stsetl w22, [sp]
stseth w23, [sp]
stsetlh w24, [sp]
stsetb w2, [sp]
stsetlb w22, [sp]
ldr x21, [sp]
add sp, sp, #16
