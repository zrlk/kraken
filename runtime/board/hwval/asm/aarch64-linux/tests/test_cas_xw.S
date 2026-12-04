// CAS/CASA/CASL/CASAL: a succeeding compare (the comparand register receives the
// old value, memory gets the new one), then a failing one (the comparand register
// receives the old value, memory is unchanged), in sizes X/W.
// B/H successes put junk in the comparand above the access size: only the low
// bits are compared, and the register receives the zero-extended old value.
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
// cas
ldr x2, [sp]
cas x2, x20, [sp]
add x3, x20, #1
cas x3, x22, [sp]
// casa
ldr x4, [sp]
casa x4, x21, [sp]
add x5, x21, #1
casa x5, x22, [sp]
// casl
ldr x6, [sp]
casl x6, x20, [sp]
add x7, x20, #1
casl x7, x22, [sp]
// casal
ldr x8, [sp]
casal x8, x21, [sp]
add x9, x21, #1
casal x9, x22, [sp]
ldr x18, [sp]
// cas
ldr w10, [sp]
cas w10, w20, [sp]
add w11, w20, #1
cas w11, w22, [sp]
// casa
ldr w12, [sp]
casa w12, w21, [sp]
add w13, w21, #1
casa w13, w22, [sp]
// casl
ldr w14, [sp]
casl w14, w20, [sp]
add w15, w20, #1
casl w15, w22, [sp]
// casal
ldr w16, [sp]
casal w16, w21, [sp]
add w17, w21, #1
casal w17, w22, [sp]
ldr x19, [sp]
add sp, sp, #16
