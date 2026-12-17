; Bare-metal kit: A-WALK's instruction sequences (awalk.c). NASM, nasm -f win64.
;
; Microsoft x64 calling convention (the image is a PE/COFF UEFI application):
; arguments in rcx, rdx, r8, r9, then on the stack above 32 bytes of shadow
; space; rbx, rbp, rdi, rsi, r12-r15 and xmm6-xmm15 are callee-saved.
;
; Every access that another CPU observes, or whose order another CPU relies
; on, is made here with plain MOV or a LOCK-prefixed read-modify-write, never
; by compiled C. Their order is program order:
; under Intel SDM Vol. 3A (253668-090US) §11.2.2, loads are not reordered with
; other loads, stores are not reordered with other stores (no string or
; non-temporal store is used), and locked instructions have a total order. awalk.c only calls these
; functions; the order of two calls is the order the CPU executes them.
;
; struct awrd (awalk.c): +0 mark, +8 want, +16 va, +24 warm, +32 deadline, +40 out
;
; u64 awalk_rd_ld(struct awrd *rd)
; u64 awalk_rd_st(struct awrd *rd)
;   The reader. Loads [warm] first if warm is not 0. Spins until [mark] == want
;   (`cmp [mark], want`), then at once loads [va] (`mov rax, [rdi]`, 48 8B 07,
;   label awalk_ld_at) or stores [va+8] (`mov [rdi+8], rax`, 48 89 47 08, label
;   awalk_st_at, then loads [va]), and writes the loaded value to rd->out.
;   Returns 0 (rd->out is the value), 1 (the #PF hook skipped the access: it
;   resumes at the end label with r9 = 1; rd->out is not written), or 2 (the
;   TSC passed rd->deadline before the mark came).
;
; void awalk_publish(const struct awop *ops, u64 n, u64 *mark, u64 val)
;   The writer. The n operations in order, each {kind, addr, value}: kind 0
;   stores value to [addr]; kind 1 zeroes the 4 KiB page at addr with 512
;   plain 8-byte stores in address order. Then `mov [mark], val` (none if mark
;   is 0).
;
; u64  awalk_ld(const u64 *p)              one MOV load
; void awalk_st(u64 *p, u64 v)             one MOV store
; u64  awalk_xchg(u64 *p, u64 v)           XCHG (locked); returns the old value
; u64  awalk_wait(const u64 *p, u64 want, u64 *hung, u64 deadline)
;   Spins until [p] == want: 0; [hung] != 0 first: 1; the TSC passes deadline
;   first: stores 1 to [hung] and returns 2.
; u64  awalk_barrier(struct awbar *b, u64 *my_sense, u64 *hung, u64 deadline)
;   A two-CPU sense barrier (count at b+0, sense at b+64): flips *my_sense;
;   LOCK XADD 1 to the count; the second CPU stores 0 to the count and then
;   the new sense; the first spins until the sense equals its own. 1: passed;
;   0: [hung] was set, or the deadline passed (then it stores 1 to [hung]).
; void awalk_copy(u64 *dst, const u64 *src, u64 n)
;   n MOV loads and stores, in address order.
; void awalk_copy_flag(u64 *dst, const u64 *src, u64 n, u64 *flag, u64 v)
;   The same, then `mov [flag], v`.
;
; u64 awalk_guarded(void (*fn)(void *), void *arg, u64 *save_rsp)
;   Calls fn(arg) and returns 0. Stores in *save_rsp the stack pointer at
;   which awalk_bail resumes it: the hook, on an unexpected #PF on the BSP,
;   returns to awalk_bail on that stack, and awalk_guarded returns 1.
;
; bm_pf_hook: vector 14 (an interrupt gate, IST 0). Saves the volatile
; general registers, calls awalk_pf(frame) and returns with iretq. xmm0-xmm5
; are not saved: the only code it resumes is awalk_rd_ld/awalk_rd_st (no xmm
; use), called from C, which keeps nothing in them across that call.
; awalk_pf retries the access (frame unchanged), skips it (RIP = the access's
; end label, saved r9 = 1), leaves the guarded call (RIP = awalk_bail, RSP =
; its stack) or does not return (an unexpected #PF on an AP: the CPU spins).

default rel
section .text

global awalk_rd_ld
global awalk_rd_st
global awalk_ld_at
global awalk_ld_end
global awalk_st_at
global awalk_st_end
global awalk_publish
global awalk_ld
global awalk_st
global awalk_xchg
global awalk_wait
global awalk_barrier
global awalk_copy
global awalk_copy_flag
global awalk_guarded
global awalk_bail
global bm_pf_hook
extern awalk_pf

awalk_rd_ld:
    push rdi
    mov r8, [rcx]
    mov rdx, [rcx+8]
    mov rdi, [rcx+16]
    mov r9, [rcx+24]
    mov r10, [rcx+32]
    test r9, r9
    jz rdld_nowarm
    mov r11, [r9]
rdld_nowarm:
    xor r9d, r9d
rdld_spin:
    cmp [r8], rdx
    je awalk_ld_at
    pause
    mov r11, rdx
    rdtsc
    shl rdx, 32
    or rax, rdx
    mov rdx, r11
    cmp rax, r10
    jb rdld_spin
    mov eax, 2
    pop rdi
    ret
awalk_ld_at:
    mov rax, [rdi]
awalk_ld_end:
    test r9, r9
    jnz rdld_skip
    mov [rcx+40], rax
    xor eax, eax
    pop rdi
    ret
rdld_skip:
    mov eax, 1
    pop rdi
    ret

awalk_rd_st:
    push rdi
    mov r8, [rcx]
    mov rdx, [rcx+8]
    mov rdi, [rcx+16]
    mov r9, [rcx+24]
    mov r10, [rcx+32]
    test r9, r9
    jz rdst_nowarm
    mov r11, [r9]
rdst_nowarm:
    xor r9d, r9d
rdst_spin:
    cmp [r8], rdx
    je awalk_st_at
    pause
    mov r11, rdx
    rdtsc
    shl rdx, 32
    or rax, rdx
    mov rdx, r11
    cmp rax, r10
    jb rdst_spin
    mov eax, 2
    pop rdi
    ret
awalk_st_at:
    mov [rdi+8], rax
awalk_st_end:
    test r9, r9
    jnz rdst_skip
    mov rax, [rdi]
    mov [rcx+40], rax
    xor eax, eax
    pop rdi
    ret
rdst_skip:
    mov eax, 1
    pop rdi
    ret

awalk_publish:
    test rdx, rdx
    jz pub_mark
pub_op:
    mov rax, [rcx]
    mov r10, [rcx+8]
    test rax, rax
    jnz pub_zero
    mov r11, [rcx+16]
    mov [r10], r11
    jmp pub_next
pub_zero:
    xor eax, eax
    mov r11d, 512
pub_zloop:
    mov [r10], rax
    add r10, 8
    dec r11d
    jnz pub_zloop
pub_next:
    add rcx, 24
    dec rdx
    jnz pub_op
pub_mark:
    test r8, r8
    jz pub_out
    mov [r8], r9
pub_out:
    ret

awalk_ld:
    mov rax, [rcx]
    ret

awalk_st:
    mov [rcx], rdx
    ret

awalk_xchg:
    mov rax, rdx
    xchg [rcx], rax
    ret

awalk_wait:
    mov r10, rdx
wait_loop:
    cmp [rcx], r10
    je wait_ok
    cmp qword [r8], 0
    jne wait_hung
    pause
    rdtsc
    shl rdx, 32
    or rax, rdx
    cmp rax, r9
    jb wait_loop
    mov qword [r8], 1
    mov eax, 2
    ret
wait_hung:
    mov eax, 1
    ret
wait_ok:
    xor eax, eax
    ret

awalk_barrier:
    mov r10, [rdx]
    xor r10, 1
    mov [rdx], r10
    mov eax, 1
    lock xadd [rcx], rax
    test rax, rax
    jz bar_wait
    mov qword [rcx], 0
    mov [rcx+64], r10
    mov eax, 1
    ret
bar_wait:
    cmp [rcx+64], r10
    je bar_ok
    cmp qword [r8], 0
    jne bar_fail
    pause
    rdtsc
    shl rdx, 32
    or rax, rdx
    cmp rax, r9
    jb bar_wait
    mov qword [r8], 1
bar_fail:
    xor eax, eax
    ret
bar_ok:
    mov eax, 1
    ret

awalk_copy:
    test r8, r8
    jz copy_out
copy_loop:
    mov rax, [rdx]
    mov [rcx], rax
    add rdx, 8
    add rcx, 8
    dec r8
    jnz copy_loop
copy_out:
    ret

awalk_copy_flag:
    mov r10, [rsp+40]
    test r8, r8
    jz cflag_out
cflag_loop:
    mov rax, [rdx]
    mov [rcx], rax
    add rdx, 8
    add rcx, 8
    dec r8
    jnz cflag_loop
cflag_out:
    mov [r9], r10
    ret

awalk_guarded:
    push rbx
    push rbp
    push rdi
    push rsi
    push r12
    push r13
    push r14
    push r15
    sub rsp, 168
    movdqa [rsp], xmm6
    movdqa [rsp+16], xmm7
    movdqa [rsp+32], xmm8
    movdqa [rsp+48], xmm9
    movdqa [rsp+64], xmm10
    movdqa [rsp+80], xmm11
    movdqa [rsp+96], xmm12
    movdqa [rsp+112], xmm13
    movdqa [rsp+128], xmm14
    movdqa [rsp+144], xmm15
    mov [r8], rsp
    mov rax, rcx
    mov rcx, rdx
    sub rsp, 32
    call rax
    add rsp, 32
    xor eax, eax
guard_out:
    movdqa xmm6, [rsp]
    movdqa xmm7, [rsp+16]
    movdqa xmm8, [rsp+32]
    movdqa xmm9, [rsp+48]
    movdqa xmm10, [rsp+64]
    movdqa xmm11, [rsp+80]
    movdqa xmm12, [rsp+96]
    movdqa xmm13, [rsp+112]
    movdqa xmm14, [rsp+128]
    movdqa xmm15, [rsp+144]
    add rsp, 168
    pop r15
    pop r14
    pop r13
    pop r12
    pop rsi
    pop rdi
    pop rbp
    pop rbx
    ret
awalk_bail:
    mov eax, 1
    jmp guard_out

; Frame on entry: error code, RIP, CS, RFLAGS, RSP, SS, with the stack 16-byte
; aligned before the CPU's pushes. After 7 pushes and 40 bytes (shadow space
; and alignment) the call is made on a 16-byte aligned stack. awalk_pf's
; argument points at the saved r11: r11, r10, r9, r8, rdx, rcx, rax, error
; code, RIP, CS, RFLAGS, RSP, SS.
bm_pf_hook:
    push rax
    push rcx
    push rdx
    push r8
    push r9
    push r10
    push r11
    mov rcx, rsp
    sub rsp, 40
    cld
    call awalk_pf
    add rsp, 40
    pop r11
    pop r10
    pop r9
    pop r8
    pop rdx
    pop rcx
    pop rax
    add rsp, 8
    iretq
