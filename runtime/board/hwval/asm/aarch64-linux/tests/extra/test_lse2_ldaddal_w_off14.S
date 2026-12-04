// FEAT_LSE2 alignment, native only in the kit: ldaddal at sp+14 (crossing a 16-byte
// boundary). Kraken checks no alignment for a non-SP base, so it completes. With
// FEAT_LSE2 an access inside a 16-byte block does not need natural alignment
// for the atomics (CAS, SWP, LD<op>); for LDAR/LDAPR/STLR that also depends on
// SCTLR_EL1.nAA, which Linux leaves 0 (alignment fault). Crossing 16 bytes faults
// (SIGBUS). A trap here is information ("Kraken allows, hardware never showed").
movz x28, #0x8000, lsl #48
adds x28, x28, x28
sub sp, sp, #32
str x1, [sp]
str x2, [sp, #8]
str x3, [sp, #16]
add x27, sp, #14
ldaddal w9, w10, [x27]
ldr x4, [sp]
ldr x5, [sp, #8]
ldr x6, [sp, #16]
add sp, sp, #32
mov x27, xzr
