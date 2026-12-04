// LDEOR in every ordering (none, A, L, AL) and size (X, W, H, B): memory gets
// old OP Rs at the access size, Rt receives the zero-extended old value. The
// operand registers rotate (x2, x22, x23, x24) and memory carries over, so each
// form starts from the previous result. Then the no-return forms (Rt = XZR/WZR)
// and the STEOR/STEORL aliases.
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
ldeor x2, x3, [sp]
ldeora x22, x4, [sp]
ldeorl x23, x5, [sp]
ldeoral x24, x6, [sp]
ldeor w2, w7, [sp]
ldeora w22, w8, [sp]
ldeorl w23, w9, [sp]
ldeoral w24, w10, [sp]
ldeorh w2, w11, [sp]
ldeorah w22, w12, [sp]
ldeorlh w23, w13, [sp]
ldeoralh w24, w14, [sp]
ldeorb w2, w15, [sp]
ldeorab w22, w16, [sp]
ldeorlb w23, w17, [sp]
ldeoralb w24, w18, [sp]
ldr x19, [sp]
ldeoral x22, xzr, [sp]
ldeora w23, wzr, [sp]
ldeorlh w24, wzr, [sp]
ldeorb w2, wzr, [sp]
ldr x20, [sp]
steor x23, [sp]
steorl x24, [sp]
steor w2, [sp]
steorl w22, [sp]
steorh w23, [sp]
steorlh w24, [sp]
steorb w2, [sp]
steorlb w22, [sp]
ldr x21, [sp]
add sp, sp, #16
