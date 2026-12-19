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
        global HeapCharge
        global SccRtAllocFast
        extern SccRtAlloc
%ifdef KRAKEN_ALLOC_SELFTEST
        extern AllocSelfTestSlow  ; alloc_selftest_x64.cc
%endif
        extern gHeapUse
        extern gHeapCells
        global ThreadPreemptTail
        extern ThreadPreempted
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
thread_xstate equ 400
thread_mxcsr equ 408
thread_fcw equ 412

; Rule L's dispatch gate, G-d (ord_x64.asm, "Rule L"), runs
; at each of the three routines that start a thread (one per
; dispatch), before any of the thread's own state is loaded and with IF = 0:
; if gTlbGen differs from this CPU's tlb_seen, CR3 is reloaded
; (SDM §5.10.4.1; serializing, SDM §11.3) and tlb_seen := the generation loaded
; before it. Fast path: one load, one compare with a gs word, one branch not
; taken; the slow block is out of line (TLB_GATE_TAIL, after the routine's
; last instruction; NASM local labels, one pair per routine). rax and rcx
; are dead at each site (loaded from the TCB below). tlb_seen's bit 63 is
; clear here: it is set only inside IdleStiHltCli, which clears it before
; it returns, and no gate runs in between.
%ifndef KRAKEN_TLB_NEG_OFF8
TLB_SEEN equ 776
%else  ; TLB_NEG=off8 (build.sh): 8 off, still in idle's padding; the TLB_SELFTEST row must FAIL
TLB_SEEN equ 784
%endif
        extern gTlbGen
%macro TLB_GATE 0
%ifndef KRAKEN_TLB_NEG_NO_DGATE  ; TLB_NEG=no_dgate (build.sh): the empty gate
  mov rax, [gTlbGen]
  cmp rax, [gs:TLB_SEEN]
  jne .tlb_slow
%endif
.tlb_back:
%endmacro
%macro TLB_GATE_TAIL 0
.tlb_slow:
  mov rcx, cr3
%ifndef KRAKEN_TLB_NEG_NO_FLUSH  ; TLB_NEG=no_flush (build.sh): the mark stored, no flush
  mov cr3, rcx
%endif
  mov [gs:TLB_SEEN], rax
  jmp .tlb_back
%endmacro

; RuntimeEnterThread(), never returns: starts or resumes the thread whose
; TCB the FS base holds with every register from the TCB (thread_x64.h:
; kSavedFull, a new thread; kSavedPreempted): the extended state from the
; XSAVE image at thread_xstate (the initial image, or the preempted
; thread's save area, which its CPU's pool already has back: nothing takes
; it before the iretq, with interrupts masked on this CPU), then MXCSR and
; the x87 control word from the TCB, the general registers, and an iretq to
; thread_rip with thread_rflags (IF set) and thread_rsp.
; The stack is 8 bytes out of 16 byte alignment because of saved rip.
RuntimeEnterThread:
  call DebugSetActiveStatus
  TLB_GATE
  ; All components enabled in xcr0
  mov rbx, fs:[thread_xstate]
  mov eax, -1
  mov edx, -1
  xrstor64 [rbx]
  ldmxcsr fs:[thread_mxcsr]
  fldcw fs:[thread_fcw]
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
  TLB_GATE_TAIL

; ThreadResumeAtCall(), never returns: resumes the thread whose TCB the FS
; base holds at the return of the routine call it blocked or yielded in
; (thread_x64.h, kSavedAtCall, kSavedAtYield): its MXCSR and x87 control
; word from the TCB (thread_x64.cc, SaveControl), its
; callee-saved registers and rsp from the TCB, where its slot entry stored
; them, the routine's results rax, rdx and rcx from the TCB (park leaves 0
; there), and interrupts on (the unit runs with them on; STI's shadow
; covers the `ret`). The kernel stack's frames are dropped.
ThreadResumeAtCall:
  TLB_GATE
  ldmxcsr fs:[thread_mxcsr]
  fldcw fs:[thread_fcw]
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
  TLB_GATE_TAIL

; The same without r12: the negative control of the thread self-test
; (THREAD_NEG=skip_r12, build.sh; thread_x64.cc), which must catch it.
ThreadResumeAtCallSkipR12:
  TLB_GATE
  ldmxcsr fs:[thread_mxcsr]
  fldcw fs:[thread_fcw]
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
  TLB_GATE_TAIL

; ThreadPreemptTail, jumped to from the interrupt stub (entry.asm,
; isr_standard_stub) in place of its iretq when ThreadPreemptCheck set
; Cpu::preempt_pending: on IST 1 with interrupts masked, [rsp] the CPU's
; frame (rip, cs, rflags, rsp, ss) and every register the interrupted
; thread's, whose TCB the FS base holds. It stores the 16 general
; registers, rip, rflags and rsp in the TCB, MXCSR and the x87 control word
; there too, and the extended state (XSAVE of every XCR0 component) in the
; save area ThreadPreemptCheck took (Cpu::preempt_area, gs:160), whose
; address goes to thread_xstate; then, on the kernel stack (free: thread
; code was interrupted, and a thread keeps no kernel frame), it calls
; ThreadPreempted (thread_x64.cc, Microsoft convention), which runs another
; thread and never returns. The IST 1 frames are dropped: the next
; interrupt starts at its top.
ThreadPreemptTail:
  mov qword [gs:152], 0
  mov fs:[thread_rax], rax
  mov fs:[thread_rdx], rdx
  mov fs:[thread_rcx], rcx
  mov fs:[thread_rbx], rbx
  mov fs:[thread_rsi], rsi
  mov fs:[thread_rdi], rdi
  mov fs:[thread_rbp], rbp
  mov fs:[thread_r8], r8
  mov fs:[thread_r9], r9
  mov fs:[thread_r10], r10
  mov fs:[thread_r11], r11
  mov fs:[thread_r12], r12
  mov fs:[thread_r13], r13
  mov fs:[thread_r14], r14
  mov fs:[thread_r15], r15
  mov rax, [rsp]        ; rip
  mov fs:[thread_rip], rax
  mov rax, [rsp + 16]   ; rflags
  mov fs:[thread_rflags], rax
  mov rax, [rsp + 24]   ; rsp
  mov fs:[thread_rsp], rax
  stmxcsr fs:[thread_mxcsr]
  fnstcw fs:[thread_fcw]
  mov rbx, [gs:160]     ; Cpu::preempt_area
  mov fs:[thread_xstate], rbx
  mov eax, -1
  mov edx, -1
  xsave64 [rbx]
  mov rsp, [gs:0]       ; the kernel stack's top, page aligned
  xor ebp, ebp
  cld
  sub rsp, 32           ; the callee's shadow space; rsp = 0 (mod 16)
  call ThreadPreempted
  ud2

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

; HeapCharge(rcx: cells) -> al, Microsoft x64 (runtime_x64.h; C++ calls it,
; with DOMAINS through DomAllocCharge, and device memory's creation): 1 and
; gHeapUse += cells if gHeapUse + cells stays within gHeapCells; else 0 and
; nothing charged. The budget is read once (a plain aligned qword load,
; atomic, 11.1.1). The charge is LOCK CMPXCHG: locked, one total order with
; every locked instruction (11.2.2), so of two CPUs charging the same old
; value one fails, and a failed CMPXCHG loads the current use into rax, from
; which the test is made again. Changes only rax, rdx, r8, r9 (volatile).
HeapCharge:
  mov r8, [rel gHeapCells]
  mov rax, [rel gHeapUse]
.again:
  mov rdx, r8
  sub rdx, rax            ; budget - use; borrow: use > budget
  jb .refuse
  cmp rcx, rdx            ; cells > budget - use
  ja .refuse
  lea r9, [rax + rcx]
  lock cmpxchg [rel gHeapUse], r9
  jne .again
  mov eax, 1
  ret
.refuse:
  xor eax, eax
  ret

; SccRtAllocFast(h: rdi, k: rsi, u: rdx) -> rax, System V: scc_rt_alloc
; (slot 0) in images without DOMAINS (runtime_x64.h). The same object as the
; C++ SccRtAlloc (runtime_x64.cc), in its usual case, with no call: k below
; 2^kHeaderLenBits, u below 2^59 (so 16u fits; no budget reaches it), bytes
; = (8 (1 + k (n + m)) + 15) & ~15 at most 16u, and bytes within this CPU's
; slab (Cpu.small_alloc_slab, _limit at gs:30h, gs:38h); then u charged to
; gHeapUse as HeapCharge does; then the slab bumped by bytes, the bytes
; zeroed, and the header h | k << kHeaderLenShift stored after the k m trace
; words; the result is the word after the header. The offsets and fields
; are pinned by static_asserts in runtime_x64.cc.
; Every other case (and a charge the budget refuses) jumps to SccRtAlloc
; with rdi, rsi, rdx as they came, BEFORE anything is charged or written:
; SccRtAlloc then makes every test again and ends the unit as it does
; (UnitAbort, UnitFault, PANIC). Once the LOCK CMPXCHG has charged u
; nothing branches there any more, so no allocation is charged twice.
; The slab is this CPU's alone, as in SccRtAlloc. Changes only rax, rcx,
; rdi, rsi, r8-r11 (caller-saved).
SccRtAllocFast:
  cmp rsi, 10000000h        ; k >= 2^28 (kHeaderLenBits)
  jae .slow
  mov rax, rdx
  shr rax, 59               ; u >= 2^59
  jnz .slow
  mov r8, rdi
  shr r8, 8                 ; n: kHeaderNShift, 14 bits
  and r8d, 3FFFh
  mov r9, rdi
  shr r9, 22                ; m: kHeaderMShift, 14 bits
  and r9d, 3FFFh
  lea rax, [r8 + r9]
  imul rax, rsi             ; k (n + m) < 2^43: no overflow
  lea rax, [rax*8 + 8 + 15]
  and rax, -16              ; bytes
  mov rcx, rdx
  shl rcx, 4                ; 16u
  cmp rax, rcx
  ja .slow
  mov r10, [gs:30h]         ; slab
  mov r11, [gs:38h]         ; limit
  sub r11, r10
  cmp rax, r11
  ja .slow
  mov r11, rax              ; bytes
  mov r8, [rel gHeapCells]  ; the charge, as HeapCharge: refused -> .slow, nothing charged
  mov rax, [rel gHeapUse]
.again:
  mov rcx, r8
  sub rcx, rax
  jb .slow
  cmp rdx, rcx
  ja .slow
  lea rcx, [rax + rdx]
  lock cmpxchg [rel gHeapUse], rcx
  jne .again
  lea rax, [r10 + r11]      ; charged: from here on no branch to .slow
  mov [gs:30h], rax
  xor ecx, ecx
.zero:                      ; bytes is a nonzero multiple of 16
  mov qword [r10 + rcx], 0
  mov qword [r10 + rcx + 8], 0
  add rcx, 16
  cmp rcx, r11
  jb .zero
  imul r9, rsi              ; k m trace words
  shl r9, 3
  shl rsi, 36               ; k << kHeaderLenShift
  or rsi, rdi
  mov [r10 + r9], rsi
  lea rax, [r10 + r9 + 8]
  ret
.slow:
%ifdef KRAKEN_ALLOC_SELFTEST
  jmp AllocSelfTestSlow     ; the self-test's record, then SccRtAlloc
%else
  jmp SccRtAlloc
%endif
