// SWP/SWPA/SWPL/SWPAL in X/W/H/B: memory gets Rs, Rt receives the zero-extended
// old value. Then the no-return form (Rt = XZR/WZR) and a swap of XZR into memory.
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
swp x20, x2, [sp]
swpa x21, x3, [sp]
swpl x22, x4, [sp]
swpal x23, x5, [sp]
swp w20, w6, [sp]
swpa w21, w7, [sp]
swpl w22, w8, [sp]
swpal w23, w9, [sp]
swph w20, w10, [sp]
swpah w21, w11, [sp]
swplh w22, w12, [sp]
swpalh w23, w13, [sp]
swpb w20, w14, [sp]
swpab w21, w15, [sp]
swplb w22, w16, [sp]
swpalb w23, w17, [sp]
ldr x18, [sp]
swpal x24, xzr, [sp]
swplh w25, wzr, [sp]
swpab w26, wzr, [sp]
swp w20, wzr, [sp]
ldr x19, [sp]
swpal xzr, x27, [sp]
ldr x24, [sp]
swpl wzr, w25, [sp]
add sp, sp, #16
