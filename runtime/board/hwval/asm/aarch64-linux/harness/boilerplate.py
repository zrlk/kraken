"""Verbatim copy of get_boilerplate from Kraken/AArch64/Test/asm_tests.py (md5 79ed394ddbd2433a4ac865a6e1d9d98f),
extracted by gen_kit.py. Do not edit: regenerate."""

def get_boilerplate(instruction_text: str) -> str:
    return f"""
.data
.align 8
_init_state: .space 248
_final_state: .space 264

.text
.globl _start
_start:
    # Read 248 bytes (31 x 8 bytes) of initial register values from stdin
    mov x0, #0          // stdin (fd 0)
    adrp x1, _init_state
    add x1, x1, :lo12:_init_state
    mov x2, #248        // length 31 * 8
    mov x8, #63         // __NR_read on arm64
    svc #0

    # Load initial register values into x1..x30, then x0
    adrp x0, _init_state
    add x0, x0, :lo12:_init_state
    ldr x1, [x0, #8]
    ldr x2, [x0, #16]
    ldr x3, [x0, #24]
    ldr x4, [x0, #32]
    ldr x5, [x0, #40]
    ldr x6, [x0, #48]
    ldr x7, [x0, #56]
    ldr x8, [x0, #64]
    ldr x9, [x0, #72]
    ldr x10, [x0, #80]
    ldr x11, [x0, #88]
    ldr x12, [x0, #96]
    ldr x13, [x0, #104]
    ldr x14, [x0, #112]
    ldr x15, [x0, #120]
    ldr x16, [x0, #128]
    ldr x17, [x0, #136]
    ldr x18, [x0, #144]
    ldr x19, [x0, #152]
    ldr x20, [x0, #160]
    ldr x21, [x0, #168]
    ldr x22, [x0, #176]
    ldr x23, [x0, #184]
    ldr x24, [x0, #192]
    ldr x25, [x0, #200]
    ldr x26, [x0, #208]
    ldr x27, [x0, #216]
    ldr x28, [x0, #224]
    ldr x29, [x0, #232]
    ldr x30, [x0, #240]
    ldr x0, [x0, #0]

# --- Test Code Start ---
{instruction_text}
# --- Test Code End ---
    # 1. Back up test's x0 into tpidr_el0 (EL0 read/write register)
    msr tpidr_el0, x0

    # 2. Get address of _final_state into x0
    adrp x0, _final_state
    add x0, x0, :lo12:_final_state

    # 3. Store x1 at _final_state[8] so x1 can be used as a scratch register
    str x1, [x0, #8]

    # 4. Read test's condition flags (NZCV) into x1 and store at _final_state[256]
    mrs x1, nzcv
    str x1, [x0, #256]

    # 5. Store registers x2 through x30
    str x2, [x0, #16]
    str x3, [x0, #24]
    str x4, [x0, #32]
    str x5, [x0, #40]
    str x6, [x0, #48]
    str x7, [x0, #56]
    str x8, [x0, #64]
    str x9, [x0, #72]
    str x10, [x0, #80]
    str x11, [x0, #88]
    str x12, [x0, #96]
    str x13, [x0, #104]
    str x14, [x0, #112]
    str x15, [x0, #120]
    str x16, [x0, #128]
    str x17, [x0, #136]
    str x18, [x0, #144]
    str x19, [x0, #152]
    str x20, [x0, #160]
    str x21, [x0, #168]
    str x22, [x0, #176]
    str x23, [x0, #184]
    str x24, [x0, #192]
    str x25, [x0, #200]
    str x26, [x0, #208]
    str x27, [x0, #216]
    str x28, [x0, #224]
    str x29, [x0, #232]
    str x30, [x0, #240]

    # 6. Save SP at _final_state[248]
    mov x1, sp
    str x1, [x0, #248]

    # 7. Restore test's original x0 from tpidr_el0 and save to _final_state[0]
    mrs x1, tpidr_el0
    str x1, [x0, #0]

    # 8. Linux sys_write(1, _final_state, 264)
    mov x0, #1          // stdout
    adrp x1, _final_state
    add x1, x1, :lo12:_final_state
    mov x2, #264        // size
    mov x8, #64         // __NR_write
    svc #0

    # 9. Linux sys_exit(0)
    mov x0, #0
    mov x8, #93         // __NR_exit
    svc #0
"""
