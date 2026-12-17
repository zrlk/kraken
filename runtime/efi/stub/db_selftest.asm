; Kraken EFI stub, x86-64: the debug-trap timing self-test's code
; (DB_SELFTEST, build.sh; db_selftest_x64.cc). Microsoft convention for the
; routines the C++ calls (rcx, rdx the arguments; rax, rcx, rdx, r8-r11
; volatile). Assembled only for the debug-trap self-test image.
;
; A round writes counter readings to the qword array at rcx:
;   [0] T0, before arming (or before the interrupt is let in);
;   [1] T1, after arming (in DbArmEntry for the rounds armed in a handler);
;   [3] T3, the first instruction after the return.
; The handlers write T2 (their first instruction) to gDbT2. Every reading is
; `lfence; rdtsc`: the counter is read once the instructions before it have
; completed locally (SDM Vol. 2A, LFENCE, p. 3-552).
        bits    64
        default rel

        section .data
        global gDbT1
        global gDbT2
        global gDbExpect
        global gDbArmTarget
        global gDbTraps
        global gDbFailures
        global gDbEoi
gDbT1: dq 0          ; DbArmEntry's reading after it armed
gDbT2: dq 0          ; the handler's first reading
gDbExpect: dq 0      ; the rip the next #DB must report
gDbArmTarget: dq 0   ; where DbArmEntry arms DR0
gDbTraps: dq 0       ; #DBs taken
gDbFailures: dq 0    ; #DBs at another rip, or without DR6.B0
gDbEoi: dq 0         ; the LAPIC's end-of-interrupt register

        section .text
        global DbRound0
        global DbRound16
        global DbRound256
        global DbRoundMem256
        global DbRoundArm16
        global DbRoundArm256
        global DbRoundDr7
        global DbRoundInt
        global DbRoundIpi
        global DbTrapEntry
        global DbIntEntry
        global DbIpiEntry
        global DbArmEntry

; The vectors (db_selftest_x64.cc installs the gates): 0x3d arms in a
; handler, 0x3e is the plain round trip. Below the device vectors (0x40,
; irq_x64.h); nothing else uses them. In the LAPIC's IRR (offset 0x210
; holds vectors 32-63; SDM Vol. 3A 13.4, Table 13-1) they are bits 29, 30.
%define ARM_VECTOR 0x3d
%define RT_VECTOR 0x3e
%define LAPIC_IRR1 0x210
%define LAPIC_ICR_LO 0x300
; Fixed delivery, level assert, shorthand self.
%define SELF_IPI ((1 << 14) | (1 << 18))

; rax := the counter, after the instructions before it completed.
%macro TSC 0
  lfence
  rdtsc
  shl rdx, 32
  or rax, rdx
%endmacro

; DbRound<N>(rcx: readings): arms DR0 at a label N instructions ahead as an
; instruction breakpoint (DR7 = 0x401: L0, R/W0 = 00 execute, LEN0 = 00;
; bit 10 reads as one; SDM Vol. 3B 20.2.4, p. 20-5), runs to it and takes
; the #DB, a fault raised before the instruction at the label executes
; (Vol. 3B 20.3.1.1, p. 20-7). DbTrapEntry clears DR7, so that instruction
; then runs. The body is N `nop`s, or (mem) 128 load-store pairs over a
; 4 KiB buffer at rdx, one 64-byte line apart (wrapping once).
%macro DB_ROUND 3
%1:
  mov r8, rcx
  mov r11, rdx         ; the buffer (TSC changes rdx)
  lea r9, [rel %%target]
  mov [rel gDbExpect], r9
  TSC
  mov [r8], rax
  mov dr0, r9          ; serializing (Vol. 3A 11.3, p. 11-19)
  mov eax, 0x401
  mov dr7, rax         ; serializing
  TSC
  mov [r8 + 8], rax
%ifidn %3, mem
%assign i 0
%rep 128
  mov r10, [r11 + (i * 64) % 4096]
  mov [r11 + (i * 64) % 4096 + 8], r10
%assign i i + 1
%endrep
%else
  times %2 nop
%endif
%%target:
  TSC
  mov [r8 + 24], rax
  ret
%endmacro

        DB_ROUND DbRound0, 0, nop
        DB_ROUND DbRound16, 16, nop
        DB_ROUND DbRound256, 256, nop
        DB_ROUND DbRoundMem256, 256, mem

; DbRoundArm<N>(rcx: readings, rdx: the LAPIC's base): the shape of a drive
; at a preemption. A self-IPI on ARM_VECTOR is made pending with interrupts
; off (the IRR bit is polled), T0, then `sti; nop`: the interrupt is taken
; after the nop (STI's one-instruction delay, Vol. 2B 4-674); DbArmEntry
; arms DR0 at the label N `nop`s on, reads T1 and returns with interrupts
; off; the N instructions run and the #DB is taken at the label.
%macro DB_ARM_ROUND 2
%1:
  mov r8, rcx
  lea r9, [rel %%target]
  mov [rel gDbArmTarget], r9
  mov [rel gDbExpect], r9
  mov dword [rdx + LAPIC_ICR_LO], ARM_VECTOR | SELF_IPI
%%pending:
  pause
  test dword [rdx + LAPIC_IRR1], 1 << (ARM_VECTOR - 32)
  jz %%pending
  TSC
  mov [r8], rax
  sti
  nop
  times %2 nop
%%target:
  TSC
  mov [r8 + 24], rax
  mov rax, [rel gDbT1]
  mov [r8 + 8], rax
  ret
%endmacro

        DB_ARM_ROUND DbRoundArm16, 16
        DB_ARM_ROUND DbRoundArm256, 256

; DbRoundDr7(rcx: readings): one write of DR7 (0x400, nothing enabled):
; T0 and T1 around it (T3 = T1).
DbRoundDr7:
  mov r8, rcx
  TSC
  mov [r8], rax
  mov eax, 0x400
  mov dr7, rax
  TSC
  mov [r8 + 8], rax
  mov [r8 + 24], rax
  ret

; DbRoundInt(rcx: readings): `int 0x3e` to DbIntEntry and back: T0 before,
; T2 in the handler, T3 after (T1 = T0).
DbRoundInt:
  mov r8, rcx
  TSC
  mov [r8], rax
  mov [r8 + 8], rax
  int RT_VECTOR
  TSC
  mov [r8 + 24], rax
  ret

; DbRoundIpi(rcx: readings, rdx: the LAPIC's base): a self-IPI on
; RT_VECTOR made pending with interrupts off, T0, `sti; nop; cli` (taken
; after the nop), DbIpiEntry, T3 (T1 = T0).
DbRoundIpi:
  mov r8, rcx
  mov dword [rdx + LAPIC_ICR_LO], RT_VECTOR | SELF_IPI
.pending:
  pause
  test dword [rdx + LAPIC_IRR1], 1 << (RT_VECTOR - 32)
  jz .pending
  TSC
  mov [r8], rax
  mov [r8 + 8], rax
  sti
  nop
  cli
  TSC
  mov [r8 + 24], rax
  ret

; Vector 1 (#DB) under DB_SELFTEST, on IST 5 (the exceptions' stack),
; interrupts off: no error
; code, [rsp] the faulting rip. Records T2, counts the trap, checks DR6.B0
; and the rip against gDbExpect, writes DR6 back to its initial value
; (0xffff0ff0, Vol. 3B 20.2.3) and DR7 to nothing enabled, and returns to
; the instruction at the breakpoint, which then runs.
DbTrapEntry:
  push rax
  push rdx
  push rcx
  TSC
  mov [rel gDbT2], rax
  inc qword [rel gDbTraps]
  mov rax, dr6
  mov rcx, [rsp + 24]  ; the frame's rip
  test eax, 1
  jz .bad
  cmp rcx, [rel gDbExpect]
  je .good
.bad:
  inc qword [rel gDbFailures]
.good:
  mov eax, 0xffff0ff0
  mov dr6, rax
  mov eax, 0x400
  mov dr7, rax
  pop rcx
  pop rdx
  pop rax
  iretq

; RT_VECTOR by `int` (DbRoundInt): records T2 and returns.
DbIntEntry:
  push rax
  push rdx
  TSC
  mov [rel gDbT2], rax
  pop rdx
  pop rax
  iretq

; RT_VECTOR by self-IPI (DbRoundIpi): records T2, ends the interrupt
; (gDbEoi) and returns; DbRoundIpi's `cli` then turns interrupts off.
DbIpiEntry:
  push rax
  push rdx
  TSC
  mov [rel gDbT2], rax
  mov rax, [rel gDbEoi]
  mov dword [rax], 0
  pop rdx
  pop rax
  iretq

; ARM_VECTOR (DbRoundArm<N>): arms DR0 at gDbArmTarget (DR7 = 0x401), reads
; T1, ends the interrupt and returns with IF clear in the frame's RFLAGS, so
; the interrupted code runs on with interrupts off, as a driven thread does.
DbArmEntry:
  push rax
  push rdx
  mov rax, [rel gDbArmTarget]
  mov dr0, rax
  mov eax, 0x401
  mov dr7, rax
  TSC
  mov [rel gDbT1], rax
  mov rax, [rel gDbEoi]
  mov dword [rax], 0
  and qword [rsp + 32], ~0x200   ; the frame's RFLAGS (rip, cs, rflags): IF
  pop rdx
  pop rax
  iretq

; The SMI counter's probe (db_selftest_x64.cc, SmiCount): MSR_SMI_COUNT
; (34H, bits 31:0, SDM Vol. 4 chapter 2) is model-specific, so its read
; runs with vector 13 (#GP) pointed at DbGpEntry, which skips the 2-byte
; rdmsr and sets gDbGpHit instead of halting the CPU.
        section .data
        global gDbGpHit
gDbGpHit: dq 0
        section .text
        global DbSafeRdmsr
        global DbGpEntry

; DbSafeRdmsr(rcx: the MSR) -> rax: its value, or 0 with gDbGpHit = 1 if the
; read faulted.
DbSafeRdmsr:
  mov qword [rel gDbGpHit], 0
  xor eax, eax
  xor edx, edx
  rdmsr
  shl rdx, 32
  or rax, rdx
  ret

; Vector 13 during DbSafeRdmsr: [rsp] the error code, then rip. Skips the
; rdmsr (0F 32) and returns with eax = edx = 0 as DbSafeRdmsr set them.
DbGpEntry:
  add rsp, 8
  add qword [rsp], 2
  mov qword [rel gDbGpHit], 1
  iretq

; The flushes before the cold rows and the DRAM rows: CLFLUSH of each line,
; then MFENCE, in one routine, so the fence comes after every flush (CLFLUSH
; is ordered by MFENCE; SDM Vol. 2A, CLFLUSH) and the timed loads that follow
; miss.
        section .text
        global DbFlushRangesFenced
        global DbFlushLinesFenced

; DbFlushRangesFenced(rcx: ranges, rdx: n): ranges is n pairs of qwords
; (start, bytes); CLFLUSH of every 64-byte line that holds a byte of
; [start, start + bytes) (one line if bytes is 0 and start is not aligned),
; for each pair in turn; then MFENCE.
DbFlushRangesFenced:
  test rdx, rdx
  jz .fence
.range:
  mov rax, [rcx]
  mov r8, rax
  add r8, [rcx + 8]          ; r8 := the end
  and rax, -64               ; rax := start's line
  jmp .test
.line:
  clflush [rax]
  add rax, 64
.test:
  cmp rax, r8
  jb .line
  add rcx, 16
  dec rdx
  jnz .range
.fence:
  mfence
  ret

; DbFlushLinesFenced(rcx: lines, rdx: n): CLFLUSH of the line at each of the
; n qword addresses at lines, in order; then MFENCE.
DbFlushLinesFenced:
  test rdx, rdx
  jz .fence
.line:
  mov rax, [rcx]
  clflush [rax]
  add rcx, 8
  dec rdx
  jnz .line
.fence:
  mfence
  ret
