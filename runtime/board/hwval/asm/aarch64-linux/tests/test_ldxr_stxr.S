// LDXR/LDAXR + STXR/STLXR, single thread, in X/W/H/B: each pair is in a retry
// loop. A store exclusive may fail spuriously (hardware may lose the monitor;
// Kraken resolves the choice from a hash of the registers, and the counter x26
// changes the hash), so the loop runs until the store succeeds: the status is 0
// and memory holds the stored value. The iteration count is not comparable and
// x26 is cleared at the end.
// NZCV is set to N=0 Z=1 C=1 V=1 first and must be unchanged at the end
// (no flags are masked).
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #16
str x1, [sp]
mov x26, xzr
retry1:
add x26, x26, #1
ldxr x2, [sp]
add x10, x2, x20
stxr w19, x10, [sp]
cbnz w19, retry1
retry2:
add x26, x26, #1
ldaxr x3, [sp]
add x11, x3, x21
stlxr w19, x11, [sp]
cbnz w19, retry2
retry3:
add x26, x26, #1
ldxr w4, [sp]
add w12, w4, w22
stlxr w19, w12, [sp]
cbnz w19, retry3
retry4:
add x26, x26, #1
ldaxr w5, [sp]
add w13, w5, w23
stxr w19, w13, [sp]
cbnz w19, retry4
retry5:
add x26, x26, #1
ldxrh w6, [sp]
add w14, w6, w24
stxrh w19, w14, [sp]
cbnz w19, retry5
retry6:
add x26, x26, #1
ldaxrh w7, [sp]
add w15, w7, w25
stlxrh w19, w15, [sp]
cbnz w19, retry6
retry7:
add x26, x26, #1
ldxrb w8, [sp]
add w16, w8, w20
stxrb w19, w16, [sp]
cbnz w19, retry7
retry8:
add x26, x26, #1
ldaxrb w9, [sp]
add w17, w9, w21
stlxrb w19, w17, [sp]
cbnz w19, retry8
ldr x18, [sp]
add sp, sp, #16
// the iteration count
mov x26, xzr
