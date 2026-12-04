// CAS/CASA/CASL/CASAL: a succeeding compare (the comparand register receives the
// old value, memory gets the new one), then a failing one (the comparand register
// receives the old value, memory is unchanged), in sizes H/B.
// B/H successes put junk in the comparand above the access size: only the low
// bits are compared, and the register receives the zero-extended old value.
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
// cash
ldrh w2, [sp]
orr w2, w2, #0xffff0000
cash w2, w20, [sp]
add w3, w20, #1
cash w3, w22, [sp]
// casah
ldrh w4, [sp]
casah w4, w21, [sp]
add w5, w21, #1
casah w5, w22, [sp]
// caslh
ldrh w6, [sp]
orr w6, w6, #0xffff0000
caslh w6, w20, [sp]
add w7, w20, #1
caslh w7, w22, [sp]
// casalh
ldrh w8, [sp]
casalh w8, w21, [sp]
add w9, w21, #1
casalh w9, w22, [sp]
ldr x18, [sp]
// casb
ldrb w10, [sp]
orr w10, w10, #0xff00
casb w10, w20, [sp]
add w11, w20, #1
casb w11, w22, [sp]
// casab
ldrb w12, [sp]
casab w12, w21, [sp]
add w13, w21, #1
casab w13, w22, [sp]
// caslb
ldrb w14, [sp]
orr w14, w14, #0xff00
caslb w14, w20, [sp]
add w15, w20, #1
caslb w15, w22, [sp]
// casalb
ldrb w16, [sp]
casalb w16, w21, [sp]
add w17, w21, #1
casalb w17, w22, [sp]
ldr x19, [sp]
add sp, sp, #16
