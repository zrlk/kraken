; Kraken EFI stub: assembler routines of the x86-64 runtime (NASM syntax),
; the host side of scc's raw ABI (runtime_x64.h, runtime_x64.cc).
;
; Linked into the x64 image like entry.asm: export a routine with `global`,
; declare it in C++ with extern "C", and it is called like any other
; function.
;
; Calling conventions: C++ in the stub uses the Microsoft x64 convention
; (arguments in rcx, rdx, r8, r9, 32 bytes of shadow space; rbx, rbp, rdi,
; rsi, rsp, r12-r15 and xmm6-xmm15 callee-saved). A routine that a raw unit
; calls, through an SccKabi slot, or that is declared KRAKEN_SCC_ABI in C++,
; uses System V instead (arguments in rdi, rsi, rdx, rcx, r8, r9; no shadow
; space; rbx, rbp, rsp, r12-r15 callee-saved).
;
; Assembled with: nasm -f win64 (COFF for lld-link; see ../build.sh).

        bits    64
        default rel

        section .text
        global RuntimeEnterThread
        global ThreadResumeAtCall
        global ThreadResumeAtCallSkipR12
        global RuntimeOnKernelStack
        global SccRtGrow
        extern GrowOnKernelStack
        extern gIsrStackBytes
        extern SccKabiFromHandler
        extern DebugSetActiveStatus

thread_gpr_block equ 160
thread_rax equ thread_gpr_block + 0
thread_rdx equ thread_gpr_block + 8 * 1
thread_rcx equ thread_gpr_block + 8 * 2
thread_rbx equ thread_gpr_block + 8 * 3
thread_rsi equ thread_gpr_block + 8 * 4
thread_rdi equ thread_gpr_block + 8 * 5
thread_rbp equ thread_gpr_block + 8 * 6
thread_rsp equ thread_gpr_block + 8 * 7
thread_r8 equ thread_gpr_block + 8 * 8
thread_r9 equ thread_gpr_block + 8 * 9
thread_r10 equ thread_gpr_block + 8 * 10
thread_r11 equ thread_gpr_block + 8 * 11
thread_r12 equ thread_gpr_block + 8 * 12
thread_r13 equ thread_gpr_block + 8 * 13
thread_r14 equ thread_gpr_block + 8 * 14
thread_r15 equ thread_gpr_block + 8 * 15
thread_rip equ 288
thread_rflags equ 296
thread_xsave equ 448

; fs should contain the thread record
; the stack is 8 bytes out of 16 byte alignment because of saved rip
RuntimeEnterThread:
  call DebugSetActiveStatus
  ; All components enabled in xcr0
  mov eax, -1
  mov edx, -1
  xrstor64 fs:[thread_xsave]
  mov rax, fs:[thread_rax]
  mov rdx, fs:[thread_rdx]
  mov rcx, fs:[thread_rcx]
  mov rbx, fs:[thread_rbx]
  mov rsi, fs:[thread_rsi]
  mov rdi, fs:[thread_rdi]
  mov rbp, fs:[thread_rbp]
  mov r8, fs:[thread_r8]
  mov r9, fs:[thread_r9]
  mov r10, fs:[thread_r10]
  mov r11, fs:[thread_r11]
  mov r12, fs:[thread_r12]
  mov r13, fs:[thread_r13]
  mov r14, fs:[thread_r14]
  mov r15, fs:[thread_r15]
  ; Vol 3 6.14.4 Stack-Switching in IA-32e Mode
  ; the interrupt stack frame is 16B aligned; the abi holds that
  ; the incoming stack will be 16B aligned, so we should be okay.
  push qword 0x10  ; SS
  push qword fs:[thread_rsp]
  push qword fs:[thread_rflags]
  push qword 0x08  ; CS
  push qword fs:[thread_rip]
  iretq

; ThreadResumeAtCall(), never returns: resumes the thread whose TCB the FS
; base holds at the return of the routine call it blocked or yielded in
; (thread_x64.h, kSavedAtCall, kSavedAtYield): its MXCSR and x87 control
; word from its XSAVE area's legacy part (thread_x64.cc, SaveControl), its
; callee-saved registers and rsp from the TCB, where its slot entry stored
; them, the routine's results rax, rdx and rcx from the TCB (park leaves 0
; there), and interrupts on (the unit runs with them on; STI's shadow
; covers the `ret`). The kernel stack's frames are dropped.
ThreadResumeAtCall:
  ldmxcsr fs:[thread_xsave + 24]
  fldcw fs:[thread_xsave]
  mov rsp, fs:[thread_rsp]
  mov rbx, fs:[thread_rbx]
  mov rbp, fs:[thread_rbp]
  mov r12, fs:[thread_r12]
  mov r13, fs:[thread_r13]
  mov r14, fs:[thread_r14]
  mov r15, fs:[thread_r15]
  mov rax, fs:[thread_rax]
  mov rdx, fs:[thread_rdx]
  mov rcx, fs:[thread_rcx]
  sti
  ret

; The same without r12: the negative control of the thread self-test
; (THREAD_NEG=skip_r12, build.sh; thread_x64.cc), which must catch it.
ThreadResumeAtCallSkipR12:
  ldmxcsr fs:[thread_xsave + 24]
  fldcw fs:[thread_xsave]
  mov rsp, fs:[thread_rsp]
  mov rbx, fs:[thread_rbx]
  mov rbp, fs:[thread_rbp]
  mov r13, fs:[thread_r13]
  mov r14, fs:[thread_r14]
  mov r15, fs:[thread_r15]
  mov rax, fs:[thread_rax]
  mov rdx, fs:[thread_rdx]
  mov rcx, fs:[thread_rcx]
  sti
  ret

; RuntimeOnKernelStack(a0: rdi, a1: rsi, a2: rdx, fn: rcx), System V, never
; returns: calls fn(a0, a1, a2) on this CPU's kernel stack (Cpu.stack_top,
; the record's first word, at gs:0), from its top. For the paths that end
; the unit (runtime_x64.cc): whatever they call runs on the kernel's stack,
; not in the unit's stack headroom, and the unit's stack is left as it was.
; Nothing returns to the kernel stack's earlier frames (the CPU left them for
; the unit at EnterThread), and interrupts run on their own stack (IST 1),
; so its whole length is free. fn must not return.
RuntimeOnKernelStack:
  mov rsp, [gs:0]  ; page aligned: rsp = 8 (mod 16) at fn's entry
  xor ebp, ebp     ; the end of the frame chain
  call rcx
  ud2

; scc_rt_grow(fp: rdi, need: rsi), System V, the unit's routine (slot 10;
; stack_x64.h): returns (delta, old base, old bytes) in (rax, rdx, rcx), as
; scc's growF does, which a C function cannot. On this CPU's kernel stack
; (gs:0, as RuntimeOnKernelStack; free while the unit runs): it calls
; GrowOnKernelStack(fp, need, out, ret) with out = three words on the
; kernel stack and ret = the unit's return address (the trampoline jumped,
; so it is the word at the unit's rsp), then loads the three words and goes
; back to the unit's stack. Like every slot entry it keeps the unit's
; callee-saved registers and rsp in the TCB's register block; the unit's
; stack is not touched here.
SccRtGrow:
  mov r11, [gs:16]      ; KRAKEN_KABI_GUARD(10) (runtime_x64.h): in handler
  cmp rsp, r11          ; context (rsp inside IST 1: Cpu::isr_stack_top,
  jae .not_handler      ; gIsrStackBytes) end the unit, before any store
  sub r11, [rel gIsrStackBytes]
  cmp rsp, r11
  jb .not_handler
  mov edi, 10
  mov rsi, [rsp]
  jmp SccKabiFromHandler
.not_handler:
  mov fs:[thread_rbx], rbx  ; as the slot entries (runtime_x64.cc,
  mov fs:[thread_rbp], rbp  ; SccKabiEntry): the unit's callee-saved
  mov fs:[thread_r12], r12  ; registers and rsp in the TCB's block
  mov fs:[thread_r13], r13
  mov fs:[thread_r14], r14
  mov fs:[thread_r15], r15
  mov fs:[thread_rsp], rsp
  mov rsp, [gs:0]       ; the kernel stack's top, page aligned
  sub rsp, 32           ; out[0..2] at [rsp]; rsp = 0 (mod 16) at the call
  mov rdx, rsp
  mov rax, fs:[thread_rsp]
  mov rcx, [rax]        ; the unit's return address
  call GrowOnKernelStack
  mov rax, [rsp]
  mov rdx, [rsp + 8]
  mov rcx, [rsp + 16]
  mov rsp, fs:[thread_rsp]
  mov rbx, fs:[thread_rbx]
  mov rbp, fs:[thread_rbp]
  mov r12, fs:[thread_r12]
  mov r13, fs:[thread_r13]
  mov r14, fs:[thread_r14]
  mov r15, fs:[thread_r15]
  ret
