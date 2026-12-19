; Kraken EFI stub, x86-64: the line self-test's code in the unit's
; convention (LINE_SELFTEST, build.sh; line_selftest_x64.cc). System V
; throughout. Assembled only for the line self-test images.
        bits    64
        default rel
        section .text
        global LineTestCode
        global LineTestCodeEnd
        global LineTestHandler
        global LineTestBusy
        global LineTestPark
%ifdef KRAKEN_LINE_PLACE_TEST
        global LinePlaceHandler
%endif

; The test env (line_selftest_x64.cc, LineTestEnv).
%define ENV_RUNS 0
%define ENV_TCB 8
%define ENV_UNPARK 16
%define ENV_MODE 24
%define ENV_PRINT 32
%define ENV_FAULT 40

LineTestCode:

; LineTestHandler(rdi: env): a handler as scc would compile one: counts its
; run, changes every general register but rsp and every vector register
; (vzeroall: the ymm upper halves too), then by env's mode calls unpark
; (slot 4) for env's thread (mode 0), print (slot 2, forbidden in a
; handler: mode 1), or loads from env's fault address (mode 2).
LineTestHandler:
  inc qword [rdi + ENV_RUNS]
  mov r10, rdi
  mov rax, 0x0bad0bad0bad0001
  mov rbx, rax
  mov rcx, rax
  mov rdx, rax
  mov rsi, rax
  mov rbp, rax
  mov r8, rax
  mov r9, rax
  mov r11, rax
  mov r12, rax
  mov r13, rax
  mov r14, rax
  mov r15, rax
  vzeroall
  sub rsp, 8           ; rsp = 0 (mod 16) at the calls
  mov rax, [r10 + ENV_MODE]
  cmp rax, 1
  je .print
  cmp rax, 2
  je .fault
  mov rdi, [r10 + ENV_TCB]
  call [r10 + ENV_UNPARK]
  add rsp, 8
  ret
.print:
  lea rdi, [r10]
  mov rsi, 8
  call [r10 + ENV_PRINT]
  ud2                  ; not reached: the guard ends the unit
.fault:
  mov rax, [r10 + ENV_FAULT]
  mov rax, [rax]
  ud2                  ; not reached: the fault ends the unit

; LineTestBusy(rdi: env, rsi: the local APIC's ICR (32-bit, xAPIC), edx:
; the ICR value, ecx: 1 in x2APIC mode (gX2apic), else 0) -> rax: a mask
; of the registers that changed. Loads a pattern into rbx, rbp, rcx,
; r8-r15 and all ones into ymm7, saves rsp, sends the self-IPI to the
; line, spins until env's run count moves, then compares. Thread code
; interrupted by the line's handler. xAPIC: the pattern, then the ICR
; store (the MMIO write that sends). x2APIC: the ICR is MSR 830h, whose
; WRMSR uses ecx, edx and eax, so the IPI is sent first with IF = 0
; (MFENCE; LFENCE before the WRMSR, SDM Vol. 3A 13.12.3), then the
; pattern, then STI: the pending interrupt is taken after STI's shadow,
; in .spin, with every register loaded. The caller enters with IF = 1
; (thread code; both forms need it to take the interrupt in .spin), so
; the STI restores IF as it was.
%macro PATTERN 0
  mov rax, 0x5a5a5a5a00000000
  lea rbx, [rax + 1]
  lea rbp, [rax + 2]
  lea rcx, [rax + 3]
  lea r8, [rax + 4]
  lea r9, [rax + 5]
  lea r10, [rax + 6]
  lea r11, [rax + 7]
  lea r12, [rax + 8]
  lea r13, [rax + 9]
  lea r14, [rax + 10]
  lea r15, [rax + 11]
  vpcmpeqb ymm7, ymm7, ymm7
  mov rax, [rdi + ENV_RUNS]
%endmacro
LineTestBusy:
  push rbx
  push rbp
  push r12
  push r13
  push r14
  push r15
  mov [gLineTestRsp], rsp
  test ecx, ecx
  jnz .x2apic
  PATTERN
  mov [rsi], edx
  jmp .spin
.x2apic:
  cli
  mfence
  lfence
  mov eax, edx
  xor edx, edx
  mov ecx, 0x830
  wrmsr
  PATTERN
  sti
.spin:
  pause
  cmp [rdi + ENV_RUNS], rax
  je .spin
  xor edx, edx
  mov rax, 0x5a5a5a5a00000000
%macro CHECK 2
  lea rsi, [rax + %2]
  cmp %1, rsi
  je %%same
  bts rdx, %2
%%same:
%endmacro
  CHECK rbx, 1
  CHECK rbp, 2
  CHECK rcx, 3
  CHECK r8, 4
  CHECK r9, 5
  CHECK r10, 6
  CHECK r11, 7
  CHECK r12, 8
  CHECK r13, 9
  CHECK r14, 10
  CHECK r15, 11
  cmp rsp, [gLineTestRsp]
  je .rsp_same
  bts rdx, 12
.rsp_same:
  vpcmpeqb ymm8, ymm8, ymm8
  vpxor ymm9, ymm7, ymm8
  vptest ymm9, ymm9
  jz .ymm_same
  bts rdx, 13
.ymm_same:
  vzeroupper
  mov rax, rdx
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbp
  pop rbx
  ret

; LineTestPark(rdi: park's slot entry) -> rax: a mask as LineTestBusy's,
; for rbx, rbp, r12-r15, rsp and ymm7 (all ones) across a call of
; scc_rt_park, during which the line's handler runs and unparks.
LineTestPark:
  push rbx
  push rbp
  push r12
  push r13
  push r14
  push r15
  mov [gLineTestRsp], rsp
  mov rax, 0x5a5a5a5a00000000
  lea rbx, [rax + 1]
  lea rbp, [rax + 2]
  lea r12, [rax + 8]
  lea r13, [rax + 9]
  lea r14, [rax + 10]
  lea r15, [rax + 11]
  vpcmpeqb ymm7, ymm7, ymm7
  sub rsp, 8           ; rsp = 0 (mod 16) at the call
  call rdi
  add rsp, 8
  xor edx, edx
  mov rax, 0x5a5a5a5a00000000
  CHECK rbx, 1
  CHECK rbp, 2
  CHECK r12, 8
  CHECK r13, 9
  CHECK r14, 10
  CHECK r15, 11
  cmp rsp, [gLineTestRsp]
  je .rsp_same
  bts rdx, 12
.rsp_same:
  vpcmpeqb ymm8, ymm8, ymm8
  vpxor ymm9, ymm7, ymm8
  vptest ymm9, ymm9
  jz .ymm_same
  bts rdx, 13
.ymm_same:
  vzeroupper
  mov rax, rdx
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbp
  pop rbx
  ret

%ifdef KRAKEN_LINE_PLACE_TEST
; LinePlaceHandler(rdi: env), LINE_PLACE_TEST (line_selftest_x64.cc,
; PlaceEnv: runs at 0, cpu at 8, off_owner at 16, the slot at 24): counts its
; run, stores the CPU it runs on (Cpu::index, gs:36), and counts a run on a
; CPU other than the slot's owner (LineSlot::owner at 40).
LinePlaceHandler:
  inc qword [rdi]
  mov eax, [gs:36]
  mov [rdi + 8], rax
  mov rcx, [rdi + 24]
  cmp rax, [rcx + 40]
  je .on_owner
  inc qword [rdi + 16]
.on_owner:
  ret
%endif

LineTestCodeEnd:

        section .data
gLineTestRsp: dq 0
