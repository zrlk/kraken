# Undefined flags: n, z, c, v

// Allocate a 32-byte frame; x10..x15 point into it
sub sp, sp, #32
mov x10, sp
add x11, sp, #8
add x12, sp, #12
add x13, sp, #14
add x14, sp, #15
add x15, sp, #16

// Store-release of every width: [0, 8) known value, [8, 12) random w1, [12, 14) negative
// halfword, [14] negative byte, [15] positive byte, [16, 24) zero, [24, 32) random x4
ldr x2, =0x7f80c3a5e1b28d96
mov w3, #0x7f
stlr x2, [x10]
stlr w1, [x11]
stlrh w2, [x12]
stlrb w2, [x13]
stlrb w3, [x14, #0]
stlr xzr, [x15]
add x15, sp, #24
stlr x4, [x15]
add x15, sp, #16

// Load-acquire, base register only
ldar x5, [x10]
ldar w6, [sp]
ldarb w7, [x13]
ldarh w8, [x12]

// Load-acquire RCpc, base register only
ldapr x9, [x11]
ldapr w16, [x15]
ldaprb w17, [x14]
ldaprh w18, [x12]

// Load-acquire RCpc, unscaled offset, zero-extending
ldapur x19, [x15, #8]
ldapur w20, [x15, #-4]
ldapurb w21, [x10, #14]
ldapurh w22, [x10, #12]

// Load-acquire RCpc, unscaled offset, sign-extending
ldapursb w23, [x10, #14]
ldapursb x24, [x13, #1]
ldapursh w25, [x12]
ldapursh x26, [x15, #-4]
ldapursw x27, [x10]
ldapursw x28, [x10, #4]
ldapursw x29, [sp, #8]

// Store-release, unscaled offset, read back: [8, 16) x5, [15] low byte of w8,
// [20, 22) low halfword of w9, [28, 32) w4
stlur x5, [x15, #-8]
stlurb w8, [x15, #-1]
stlurh w9, [sp, #20]
stlur w4, [x10, #28]
ldr x0, [sp, #8]
ldr x2, [sp, #16]
ldr x3, [sp, #24]

// Restore SP and clear the frame addresses
add sp, sp, #32
ldapursw x30, [sp, #-32]
mov x10, #0
mov x11, #0
mov x12, #0
mov x13, #0
mov x14, #0
mov x15, #0
