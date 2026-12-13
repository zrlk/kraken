; Kraken EFI stub: the final halt loop (x86-64, NASM syntax).
;
; kraken_halt never returns: it masks interrupts and halts, and jumps back
; if the CPU wakes (an NMI or SMI resumes after HLT). Called by stub_x64.cc (halt_forever)
; after ExitBootServices (or after giving up), when no firmware service may
; be used any more.
;
; Assembled with: nasm -f win64 (COFF for lld-link; see ../build.sh).

        bits    64
        default rel

        section .text

        global  kraken_halt
kraken_halt:
        cli
.loop:
        hlt
        jmp     .loop

; outb_wait port, immediate writes immediate to port and waits
; clobbers al
%macro outb_wait 2
  mov al, %2
  out %1, al
  xor al, al
  out 0x80, al  ; io_wait
%endmacro

        extern CpuEntryPoint
        extern gLongModeGDTP
        extern gLongModeIDTP
        extern DebugSetIdleStatus

; EnterRuntime(rcx: gCpus, rdx: CpuRecordSize)
        global EnterRuntime
EnterRuntime:
  cli
  cld

  ; Mask all PIC interrupts and remap vectors outside of the exception
  ; range. Otherwise we could mistake a spurious interrupt for an
  ; exception.

  outb_wait 0xA1, 0xFF  ; mask primary PIC interrupts
  outb_wait 0x21, 0xFF  ; mask secondary PIC interrupts
  outb_wait 0x20, 0x11  ; init primary PIC (ICW1_INIT | ICW1_ICW4)
  outb_wait 0xA0, 0x11  ; init secondary PIC
  outb_wait 0x21, 0x20  ; set primary PIC vector offset
  outb_wait 0xA1, 0x20  ; set secondary PIC vector offset
  outb_wait 0x21, 4     ; primary PIC -> secondary PIC
  outb_wait 0xA1, 2     ; secondary PIC cascade identity
  outb_wait 0x21, 0x01  ; primary PIC should use 8086 mode
  outb_wait 0xA1, 0x01  ; secondary PIC should use 8086 mode

  ; Turn on SSE and AVX support (and FXSAVE/FXRSTOR)

  mov rax, cr0
  and ax, 0xFFFB  ; clear CR0.EM (2)
  or ax, 2        ; set CR0.MP (1)
  mov cr0, rax

  mov rax, cr4
  or rax, 3 << 9   ; set CR4.OSFXSR and CR4.OSXMMEXCPT (10, 9)
  or rax, 1 << 18  ; set CR4.OSXSAVE (18)
  mov cr4, rax

  mov rsi, rcx    ; Save rcx.
  mov rdi, rdx    ; Save rdx.

  xor rcx, rcx
  xgetbv          ; Load xcr0
  or rax, 7       ; Enable avx, sse, x87
  xsetbv          ; Save xcr0

  ; Figure out which processor we are and load the relevant record.

  mov eax, 1      ; For cpuid.
  xor ecx, ecx    ; For cpuid.
  cpuid
  mov rcx, rsi    ; Restore rcx.
  mov rdx, rdi    ; Restore rdx.
  shr ebx, 24     ; Find (the actual) CPU id.

  mov rax, rdx
  xor rdx, rdx
  mul rbx
  add rcx, rax
  mov rsp, [rcx]    ; Set up stack.

  ; Set up the final GDT.
  mov rax, [gLongModeGDTP]
  lgdt [rax]

  ; There's no better way to do this in long mode.
  push 0x10        ; stack segment
  push qword [rcx] ; rsp
  pushf            ; rflags
  push 0x8         ; code segment
  mov rax, _PastIret
  push rax         ; rip mr. delicious
  iretq

_PastIret:
  mov ax, 0x10
  mov ds, ax
  mov es, ax
  mov fs, ax
  mov gs, ax

  mov ax, word [rcx + 8]
  ltr ax

  mov rax, [gLongModeIDTP]
  lidt [rax]

  call CpuEntryPoint

  ; It's useful to know when IdleLoopSti <= rip < IdleLoopEnd
global IdleLoopSti
global IdleLoopPostSti
global IdleLoopEnd
  ; We fall through to the idle loop here.
IdleLoopSti:
  call DebugSetIdleStatus
  sti
IdleLoopPostSti:
  hlt
  jmp IdleLoopPostSti
IdleLoopEnd:
  nop

  ; See 6.14.2 64-Bit Mode Stack Frame for alignment information.
  ; This might be not ideal.

  ; SS
  ; RSP
  ; RFLAGS
  ; CS
  ; RIP           <- Top of stack for iretq.
  ; Error code
  ; Vector number <- RSP
; A CPU exception (vectors 0-31), on its IST (5; NMI, #DF and #MC on 2-4;
; stub_x64.cc, kExceptionIst): [rsp] the vector, [rsp + 8] the error code
; (0 for the vectors without one), then the CPU's frame, rip first, the
; interrupted rsp at [rsp + 40]. TrapStub (stub_x64.cc; Microsoft
; convention; its fifth argument, the interrupted rsp, on the stack above
; the shadow space) reports it in a trap frame and halts this CPU; it does
; not return.
        extern TrapStub
isr_stub:
  mov rcx, [rsp]       ; vector
  mov rdx, [rsp + 8]   ; error code
  mov r8, [rsp + 16]   ; rip
  mov r9, cr2
  mov rax, [rsp + 40]  ; the interrupted rsp
  and rsp, -16
  cld                  ; the convention wants DF clear (isr_standard_stub)
  sub rsp, 48          ; the callee's shadow space, its fifth argument, a pad
  mov [rsp + 32], rax  ; the fifth argument
  call TrapStub
  jmp $

extern InterruptStub
extern ThreadPreemptCheck
extern ThreadPreemptTail

; An interrupt (vectors 32-255), on the IST 1 stack: [rsp] the vector, then
; the CPU's frame, rip first. InterruptStub (stub_x64.cc; Microsoft
; convention) handles it and returns here; the registers the convention lets
; it change (rax, rcx, rdx, r8-r11, xmm0-xmm5) are saved around it. Then
; ThreadPreemptCheck(frame) (thread_x64.cc, Microsoft convention; rcx = the
; CPU's frame) says whether the interrupted thread is to be preempted
; (Cpu::preempt_pending, gs:152); if so, once every register is the
; interrupted code's again, the tail (runtime.asm, ThreadPreemptTail) saves
; the thread instead of the iretq.
; The stack at the call: in 64-bit mode the CPU aligns rsp to 16 bytes before
; it pushes its frame of 5 qwords (SDM Vol. 3A 7.14.2, p. 7-21), so rsp = 8
; (mod 16) at the entry stub and 0 after its vector push. The 8-byte pad
; below makes it 8, the 7 register pushes 0, the xmm area (0x60) and the
; callee's shadow space (32) keep it 0, and the call leaves 8 (mod 16) at the
; callee's entry, as the convention wants.
; DF: an interrupt gate does not clear it, and the convention wants it clear
; on entry to a function; iretq restores the interrupted code's RFLAGS.
isr_standard_stub:
  sub rsp, 8           ; the pad
  push rax
  push rcx
  mov rcx, [rsp + 0x18] ; vector
  push rdx
  push r8
  push r9
  push r10
  push r11 ; stack is now 16B aligned
%ifdef KRAKEN_DRIVE_POLICY
  ; No handler runs with a drive's breakpoints armed (a line's
  ; handler is unit code); the exit below arms them again.
  cmp qword [gs:DRIVE_ACTIVE], 0
  je .dr7_off
  xor r11d, r11d
  mov dr7, r11
.dr7_off:
%endif
  sub rsp, 0x60
  movdqa [rsp], xmm0
  movdqa [rsp + 0x10], xmm1
  movdqa [rsp + 0x20], xmm2
  movdqa [rsp + 0x30], xmm3
  movdqa [rsp + 0x40], xmm4
  movdqa [rsp + 0x50], xmm5
  cld
  sub rsp, 32          ; the callee's shadow space
  call InterruptStub
  lea rcx, [rsp + 200] ; the CPU's frame: past the shadow space (32), the
                       ; xmm area (0x60), 7 registers, the pad and the vector
%ifdef KRAKEN_DRIVE_POLICY
  mov rdx, rbp         ; the interrupted rbp (callee-saved, so still the
                       ; thread's: InterruptStub kept it), for the lookup
%endif
  call ThreadPreemptCheck
  add rsp, 32
  movdqa xmm0, [rsp]
  movdqa xmm1, [rsp + 0x10]
  movdqa xmm2, [rsp + 0x20]
  movdqa xmm3, [rsp + 0x30]
  movdqa xmm4, [rsp + 0x40]
  movdqa xmm5, [rsp + 0x50]
  add rsp, 0x60
%ifdef KRAKEN_DRIVE_POLICY
  ; A drive still live (not ended by the check) is armed again for
  ; the thread the iretq returns to; r11 is restored just below.
  cmp qword [gs:DRIVE_ACTIVE], 0
  je .dr7_stays
  mov r11, [gs:DRIVE_DR7]
  mov dr7, r11
.dr7_stays:
%endif
  pop r11
  pop r10
  pop r9
  pop r8
  pop rdx
  pop rcx
  pop rax
  add rsp, 0x10 ; pop vector qword
  cmp qword [gs:152], 0  ; Cpu::preempt_pending
  jne ThreadPreemptTail
  iretq


; IrqCallHandler(rcx: handler, rdx: env, r8: vector), Microsoft convention:
; calls handler(env, vector) with the System V convention (irq_x64.h). Under
; Microsoft rdi, rsi and xmm6-xmm15 belong to the caller, under System V to
; the callee; clang would save the two integer registers around a sysv_abi
; call, but this stub is built -mgeneral-regs-only, so the vector registers
; are saved here. The ymm and zmm upper halves are not saved (neither are
; they for any interrupt today).
        global IrqCallHandler
IrqCallHandler:
  push rdi
  push rsi             ; rsp = 8 (mod 16): the return address and 2 pushes
  sub rsp, 0xa8        ; 10 xmm registers and 8 bytes: rsp = 0 (mod 16)
  movdqa [rsp], xmm6
  movdqa [rsp + 0x10], xmm7
  movdqa [rsp + 0x20], xmm8
  movdqa [rsp + 0x30], xmm9
  movdqa [rsp + 0x40], xmm10
  movdqa [rsp + 0x50], xmm11
  movdqa [rsp + 0x60], xmm12
  movdqa [rsp + 0x70], xmm13
  movdqa [rsp + 0x80], xmm14
  movdqa [rsp + 0x90], xmm15
  mov rdi, rdx
  mov rsi, r8
  call rcx             ; System V wants rsp = 0 (mod 16) at the call
  movdqa xmm6, [rsp]
  movdqa xmm7, [rsp + 0x10]
  movdqa xmm8, [rsp + 0x20]
  movdqa xmm9, [rsp + 0x30]
  movdqa xmm10, [rsp + 0x40]
  movdqa xmm11, [rsp + 0x50]
  movdqa xmm12, [rsp + 0x60]
  movdqa xmm13, [rsp + 0x70]
  movdqa xmm14, [rsp + 0x80]
  movdqa xmm15, [rsp + 0x90]
  add rsp, 0xa8
  pop rsi
  pop rdi
  ret

; LineEntry(rdi: slot, rsi: vector), System V: an interrupt line's handler
; in the vector registry (line_x64.h), called by IrqDispatch through
; IrqCallHandler, which with isr_standard_stub has saved rax, rcx, rdx,
; rsi, rdi, r8-r11 and xmm0-xmm15. The bound handler is unit code that may
; change any register, so LineEntry saves the rest of the general
; registers (rbx, rbp, r12-r15) and the whole extended state (XSAVE of
; every component XCR0 enables: x87, MXCSR, the ymm upper halves, ...) in
; gLineXsave, one area: handlers do not nest (IF = 0 throughout) and lines
; are taken by one CPU. Then one aligned 16-byte load of the slot's
; closure (code, env), and code(env) if code is not 0, with rdi = env, rsp
; 16-byte aligned at the call and DF clear; its rsp is kept in
; gLineSavedRsp, since the handler may change rbp as well.
        global LineEntry
LineEntry:
  push rbx
  push rbp
  push r12
  push r13
  push r14
  push r15
  mov r12, rdi
  mov rbx, [gLineXsave]
  mov eax, -1
  mov edx, -1
  xsave64 [rbx]
  movdqa xmm0, [r12 + 16]  ; the closure, one 16-byte access
  movq rax, xmm0           ; code
  punpckhqdq xmm0, xmm0
  movq rdi, xmm0           ; env
  test rax, rax
  jz .restore
  inc qword [r12 + 56]     ; LineSlot::runs
  mov [gLineSavedRsp], rsp
  and rsp, -16
  cld
  call rax
  mov rsp, [gLineSavedRsp]
.restore:
  mov rbx, [gLineXsave]
  mov eax, -1
  mov edx, -1
  xrstor64 [rbx]
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbp
  pop rbx
  ret

; LineSwapClosure(rdi: closure, rsi: code, rdx: env, rcx: old), System V:
; old[0..1] := closure[0..1] with one aligned 16-byte load, then
; closure[0..1] := (code, env) with one aligned 16-byte store (atomic on
; processors with AVX, SDM Vol. 3A 11.1.1; rebind calls it with
; interrupts masked on the only CPU that takes the line either way).
        global LineSwapClosure
LineSwapClosure:
  movdqa xmm0, [rdi]
  movq xmm1, rsi
  movq xmm2, rdx
  punpcklqdq xmm1, xmm2
  movdqa [rdi], xmm1
  movdqu [rcx], xmm0
  ret

%ifdef KRAKEN_DRIVE_POLICY
; The drive (thread_x64.cc, "The drive"): Cpu::drive_active and
; Cpu::drive_dr7 (static_asserts there).
DRIVE_ACTIVE equ 552
DRIVE_DR7 equ 560
        global DriveDbEntry
        extern DriveStop
; #DB (vector 1) under DRIVE_POLICY, a drive's stop, on IST 1 (stub_x64.cc,
; the IDT: KRAKEN_DRIVE_DB_GATE, KRAKEN_DRIVE_DB_IST), so that its tail is the
; interrupts' (ThreadPreemptTail drops IST 1's frames). That is sound only if
; no #DB comes while an IST 1 frame is live, since the same IST restarts at
; its top: the drive's breakpoints are execute breakpoints at unit
; addresses only, never data breakpoints; every interrupt entry clears DR7
; before its handler runs (isr_standard_stub), so a handler running
; unit code cannot hit one; the interrupt gate clears TF; and nothing else
; sets DR0-DR7 or TF in such an image. DriveStop (thread_x64.cc) stops the
; system on a #DB that is not a stop in unit code on the thread's stack.
; DR7 is cleared first; then as isr_standard_stub, with DriveStop(frame) for
; InterruptStub and the check: it ends the drive and may set
; Cpu::preempt_pending, and the tail saves the thread at the stop.
DriveDbEntry:
  push qword 1         ; the vector, as ISR_STANDARD pushes it
  sub rsp, 8           ; the pad
  push rax
  push rcx
  push rdx
  push r8
  push r9
  push r10
  push r11
  xor r11d, r11d
  mov dr7, r11
  sub rsp, 0x60
  movdqa [rsp], xmm0
  movdqa [rsp + 0x10], xmm1
  movdqa [rsp + 0x20], xmm2
  movdqa [rsp + 0x30], xmm3
  movdqa [rsp + 0x40], xmm4
  movdqa [rsp + 0x50], xmm5
  cld
  sub rsp, 32
  lea rcx, [rsp + 200] ; the CPU's frame, as in isr_standard_stub
  mov rdx, rbp         ; the thread's rbp (nothing above changed it)
  call DriveStop
  add rsp, 32
  movdqa xmm0, [rsp]
  movdqa xmm1, [rsp + 0x10]
  movdqa xmm2, [rsp + 0x20]
  movdqa xmm3, [rsp + 0x30]
  movdqa xmm4, [rsp + 0x40]
  movdqa xmm5, [rsp + 0x50]
  add rsp, 0x60
  pop r11
  pop r10
  pop r9
  pop r8
  pop rdx
  pop rcx
  pop rax
  add rsp, 0x10
  cmp qword [gs:152], 0  ; Cpu::preempt_pending
  jne ThreadPreemptTail
  iretq
%endif

%macro ISR_STANDARD 1
  global InitIsr%1
  InitIsr%1:
    push qword %1
    jmp isr_standard_stub
%endmacro

%macro ISR_NOERR 1
  global InitIsr%1
  InitIsr%1:
    ; cli              ; nb: this is not necessary for interrupt gates
    push qword 0
    push qword %1
    jmp isr_stub
%endmacro

%macro ISR_ERR 1
  global InitIsr%1
  InitIsr%1:
    ; cli              ; nb: this is not necessary for interrupt gates
    push qword %1
    jmp isr_stub
%endmacro

; Vectors 0-31 are reserved by the system.
; A fault saves RIP at the faulting instruction.
; A trap saves RIP at the following instruction.
; The NMI handler cannot nest. NMIs are blocked until the next iret.
%assign intnum 0
%rep 8
  ISR_NOERR intnum
  ; 0 #DE Divide Error - Fault
  ; 1 #DB Debug Exception - Fault/Trap
  ; 2     NMI - Interrupt
  ; 3 #BP Breakpoint - Trap (int3)
  ; 4 #OF Overflow - Trap (into)
  ; 5 #BR Bound - Fault (bound)
  ; 6 #UD Undefined - Fault
  ; 7 #NM Math coprocessor - Fault
%assign intnum intnum + 1
%endrep
  ISR_ERR 8        ; #DF Double Fault - Abort (err: 0)
  ISR_NOERR 9      ;     Coprocessor segment overrun
  ISR_ERR 10       ; #TS Invalid TSS - Fault
  ISR_ERR 11       ; #NP Segment not present - Fault
  ISR_ERR 12       ; #SS Stack segment fault - Fault
  ISR_ERR 13       ; #GP General protection fault - Fault
  ISR_ERR 14       ; #PF Page fault - Fault: never resolved, a trap
  ISR_NOERR 15     ;     Mystery
  ISR_NOERR 16     ; #MF Math fault x87 - Fault
  ISR_ERR 17       ; #AC Alignment check - Fault (arr: 0)
  
  ISR_NOERR 18     ; 18 #MC Machine check - Abort
  ISR_NOERR 19     ; 19 #XM SIMD exception - Fault
  ISR_NOERR 20     ; 20 #VE Virtualization exception - Fault
  ISR_ERR 21       ; 21 #CP Control protection - Fault (CET indirect branch)

%assign intnum 22
%rep 10
  ; 22-31 are reserved.
  ISR_NOERR intnum
%assign intnum intnum + 1
%endrep

%assign intnum 32
%rep 224
  ; 32-255 are interrupts.
  ISR_STANDARD intnum
%assign intnum intnum + 1
%endrep

; LineEntry's state: the XSAVE area (line_x64.cc zeroes it and sets
; gLineXsave on the first LineCreate; XsaveAreaBytes must fit) and the
; handler's saved rsp.
        section .data
        global gLineXsave
        global gLineSavedRsp
        global gLineXsaveAreaBytes
gLineXsave: dq 0
gLineSavedRsp: dq 0
gLineXsaveAreaBytes: dq 16384
        section .bss align=64
        global gLineXsaveArea
gLineXsaveArea: resb 16384
