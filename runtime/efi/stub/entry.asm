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
        extern gApicIds
        extern gCpuCount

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

  ; This CPU's APIC id (ebx): CPUID.0BH:EDX, the whole 32-bit id in both
  ; xAPIC and x2APIC mode, when leaf 0BH exists (subleaf 0's EBX not 0);
  ; otherwise CPUID.01H:EBX[31:24] (SDM Vol. 3A 13.12.8.1). As
  ; ThisApicId (stub_x64.cc), which gave the BSP's.
  xor eax, eax
  cpuid
  cmp eax, 0xB
  jb .id_leaf1
  mov eax, 0xB
  xor ecx, ecx
  cpuid
  test ebx, ebx
  jz .id_leaf1
  mov ebx, edx
  jmp .id_found
.id_leaf1:
  mov eax, 1
  xor ecx, ecx
  cpuid
  shr ebx, 24
.id_found:
  mov rcx, rsi    ; Restore rcx.
  mov rdx, rdi    ; Restore rdx.

  ; The record is gCpus[index], index this APIC id's place
  ; in gApicIds[0..gCpuCount) (filled before the APs start; the BSP's is 0).
  lea r8, [gApicIds]
  mov r9d, [gCpuCount]
  xor eax, eax
.find_index:
  cmp eax, r9d
  jae .no_index
  cmp [r8 + rax*4], ebx
  je .found_index
  inc eax
  jmp .find_index
.no_index:        ; not in the table: never started, so not reached
  hlt
  jmp .no_index
.found_index:
  mov ebx, eax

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
  ; We fall through to the idle loop here. No joined CPU (smp_joined) gets
  ; here: an AP joins in SmpApJoin, which does not return, and the boot CPU
  ; returns from CpuEntryPoint only before it joins (smp_x64.cc,
  ; SmpBspBarrier); so rule L's idle bit (ord_x64.asm) is not needed here.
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
extern gX2apic
extern ThreadPreemptCheck
extern ThreadPreemptTail

; An interrupt (vectors 32-255), on the IST 1 stack: [rsp] the vector, then
; the CPU's frame, rip first. InterruptStub (stub_x64.cc; Microsoft
; convention) handles it and returns here; the registers the convention lets
; it change (rax, rcx, rdx, r8-r11, xmm0-xmm5) are saved around it. Then
; ThreadPreemptCheck(frame, work) (thread_x64.cc, Microsoft convention; rcx =
; the CPU's frame, rdx = this CPU's wake work, below) says whether the
; interrupted thread is to be preempted
; (Cpu::preempt_pending, gs:152); if so, once every register is the
; interrupted code's again, the tail (runtime.asm, ThreadPreemptTail) saves
; the thread instead of the iretq.
; InterruptStub returns whether the interrupt is to be ended; the EOI is
; written here, between it and the check.
; The stack at the call: in 64-bit mode the CPU aligns rsp to 16 bytes before
; it pushes its frame of 5 qwords (SDM Vol. 3A 7.14.2, p. 7-21), so rsp = 8
; (mod 16) at the entry stub and 0 after its vector push. The 8-byte pad
; below makes it 8, the 7 register pushes 0, the xmm area (0x60) and the
; callee's shadow space (32) keep it 0, and the call leaves 8 (mod 16) at the
; callee's entry, as the convention wants.

; Cpu::wake_remote and Cpu::wake_head, %gs offsets (static_asserts in
; thread_x64.cc, next to preempt_pending's).
CPU_WAKE_REMOTE equ 712
CPU_WAKE_HEAD equ 96
; Cpu::hand_remote (static_assert in thread_x64.cc, at its end).
CPU_HAND_REMOTE equ 704
; Rule L: Cpu::tlb_seen (as ord_x64.asm's TLB_SEEN) and the generation.
%ifndef KRAKEN_TLB_NEG_OFF8
TLB_SEEN equ 776
%else  ; TLB_NEG=off8 (build.sh): 8 off, still in idle's padding; the TLB_SELFTEST row must FAIL
TLB_SEEN equ 784
%endif
        extern gTlbGen

; Restartable sequences (rseq_x64.h, rseq_load_x64.cc). The table, read
; in place: gRseqWords (entry i at + 40 i: start, commit, restart, fail,
; kind at RSEQ_E_*, offsets from gRseqBase), gRseqN, and the span
; [gRseqLo, gRseqHi) = [restart_0, commit_last) as addresses (0, 0 with no
; entry), all read-only after the loader. The allocation routine's window
; (alloc_fast_x64.asm, gAllocFastWin: R, S, C), checked before the table's span.
; The per-CPU words (Cpu, x64.h, at 896; RSEQ_SELFTEST's layout line and
; thread_x64.cc's static_assert check these offsets against offsetof): the
; streak's window R and C, its count, a pass due and for which TCB, a pass
; live, the pass length (us), and the counts (992 left to the CPU mask
; word).
        extern gRseqWords
        extern gRseqBase
        extern gAllocFastWin
        extern gRseqN
        extern gRseqLo
        extern gRseqHi
        extern gTimerMode
        extern gTicksPerUsec
        extern ThreadTimerArm
RSEQ_E_START equ 0
RSEQ_E_COMMIT equ 8
RSEQ_E_RESTART equ 16
RSEQ_E_FAIL equ 24
RSEQ_E_KIND equ 32
RSEQ_FB_R equ 896
RSEQ_FB_C equ 904
RSEQ_FB_N equ 912
RSEQ_FB_DUE equ 920
RSEQ_FB_T equ 928
RSEQ_FB_ACT equ 936
RSEQ_FB_L equ 944
RSEQ_REWINDS equ 952
RSEQ_FB equ 960
RSEQ_FB_OVERRUN equ 968
RSEQ_FB_SKIPPED equ 976
RSEQ_DRIVE_HITS equ 984
RSEQ_KWIN equ 1000         ; 992 is the CPU mask word's (Cpu::cpu_word_992)
RSEQ_K1 equ 1008
RSEQ_ENTRIES equ 1016
%ifdef KRAKEN_RSEQ_SELFTEST
CPU_INDEX equ 36           ; Cpu::index
RSEQ_TEST_CPUS equ 8       ; the CPUs RSEQ_SELFTEST's log covers
%endif
CPU_CURRENT equ 72         ; Cpu::current
RSEQ_K equ 8               ; interrupt-caused rewinds of one window in a row before a pass
RSEQ_L_MIN equ 2           ; the pass length, us: 2, doubled at each overrun up to 8
RSEQ_L_MAX equ 8
RSEQ_FB_VECTOR equ 0xF0    ; the timer's vector during a pass (irq_x64.h, kRseqFbVector)
RSEQ_TPR_PASS equ 14       ; CR8 during a pass: holds back classes 2-14 (SDM Vol. 3A 13.8.3.1)

; RSEQ_REWIND slot, slow, back, kslow: at an interrupt entry, with rax and
; rcx saved and the interrupted rip at [rsp + slot]. Clears the pass-due
; mark (rseq_fb_due; set again only by this entry's slow block). Fast path:
; a rip in the allocation routine's [.r, .c) goes to `kslow` (RSEQ_KWIN); a
; rip outside [gRseqLo, gRseqHi) ends the streak (rseq_fb_n := 0); four
; loads of the window's and the span's words, four compares. Inside the
; span the out-of-line block `slow` (RSEQ_SLOW) decides; both come back to
; `back`. Test images (KRAKEN_RSEQ_ENTRIES, build.sh) count every entry
; (rseq_entries: the rate the report prints); product images do not.
; RSEQ_NEG=no_rewind: empty.
%macro RSEQ_REWIND 4
%ifndef KRAKEN_RSEQ_NEG_NO_REWIND
  mov qword [gs:RSEQ_FB_DUE], 0
  mov rax, [rsp + %1]
%ifdef KRAKEN_RSEQ_SELFTEST
  ; RSEQ_SELFTEST's landing histogram: the interrupted rip before any
  ; rewind, in this CPU's log word 132 (rseq_selftest_x64.cc). rcx is
  ; free here; rdx is kept.
  mov ecx, [gs:CPU_INDEX]
  cmp ecx, RSEQ_TEST_CPUS
  jae %%test_landed
  shl ecx, 11
  push rdx
  lea rdx, [rel gRseqTestLog]
  mov [rdx + rcx + 132 * 8], rax
  pop rdx
%%test_landed:
%endif
%ifdef KRAKEN_RSEQ_ENTRIES
  inc qword [gs:RSEQ_ENTRIES]
%endif
  cmp rax, [rel gAllocFastWin]
  jb %%unit
  cmp rax, [rel gAllocFastWin + 16]
  jb %4
%%unit:
  cmp rax, [rel gRseqLo]
  jb %%miss
  cmp rax, [rel gRseqHi]
  jb %2
%%miss:
  mov qword [gs:RSEQ_FB_N], 0
%endif
%3:
%endmacro

; RSEQ_SLOW slot, slow, back, streak: RSEQ_REWIND's out-of-line block, rax
; the rip, gRseqLo <= rax < gRseqHi (so N >= 1 and restart_0 <= rax).
; The table is read in place (rseq_x64.h): entry i at gRseqWords + 40 i,
; its fields RSEQ_E_* as offsets from gRseqBase; r11 holds the rip as such
; an offset. Bisects on restart for i, the last entry with restart_i <= rip
; (the loader's order, commit_i <= restart_{i+1}, makes it the only entry
; that can hold the rip). A window (kind 0) or an allocation block (kind 1,
; at every interrupt entry) with start_i <= rip < commit_i is rewound: the
; frame's rip := restart_i, unless the rip is restart_i itself (a kind-1
; block's restart may equal its start), which is at the restart point. A
; kind-1 rip in (restart_i, commit_i) past start_i is counted (rseq_k1). With
; streak = 1 (an interrupt) a rewind is counted (rseq_rewinds) and the
; streak goes on: the same entry (R) adds one, another starts at 1; at
; RSEQ_K, with no pass live, the pass is due at this entry's iretq for the
; running thread (rseq_fb_due, rseq_fb_t). A rip in [restart_i, start_i]
; keeps the streak if it is the streak's entry. Anything else ends it. With
; streak = 0 (a drive's #DB) a rewind is counted in rseq_drive_hits (the
; drive never stops in a window: want 0). Saves rdx, r8-r11; the rip slot is
; 40 further. The NEGs: restart_at_start (rip := start), commit_incl (a rip
; at commit rewinds), no_fallback (no pass is ever due), no_kind1 (a kind-1
; rip is counted, not rewound).
%macro RSEQ_SLOW 4
%2:
  push rdx
  push r8
  push r9
  push r10
  push r11
  mov r8, [rel gRseqWords]
  mov r11, rax
  sub r11, [rel gRseqBase]
  xor ecx, ecx
  mov rdx, [rel gRseqN]
%%bisect:
  lea r9, [rcx + 1]
  cmp r9, rdx
  jae %%found
  lea r9, [rcx + rdx]
  shr r9, 1
  lea r10, [r9 + r9 * 4]
  cmp [r8 + r10 * 8 + RSEQ_E_RESTART], r11
  ja %%upper
  mov rcx, r9
  jmp %%bisect
%%upper:
  mov rdx, r9
  jmp %%bisect
%%found:
  lea r10, [rcx + rcx * 4]
  lea r10, [r8 + r10 * 8]
  cmp r11, [r10 + RSEQ_E_COMMIT]
%ifdef KRAKEN_RSEQ_NEG_COMMIT_INCL
  ja %%out
%else
  jae %%out
%endif
  mov rdx, [r10 + RSEQ_E_KIND]
  cmp rdx, 1
  ja %%out
  cmp r11, [r10 + RSEQ_E_START]
  jb %%at_restart
  cmp r11, [r10 + RSEQ_E_RESTART]
  je %%at_restart
  test rdx, rdx
  jz %%kind_ok
  inc qword [gs:RSEQ_K1]
%ifdef KRAKEN_RSEQ_NEG_NO_KIND1
  jmp %%out
%endif
%%kind_ok:
%ifdef KRAKEN_RSEQ_NEG_RESTART_AT_START
  mov rdx, [r10 + RSEQ_E_START]
%else
  mov rdx, [r10 + RSEQ_E_RESTART]
%endif
  add rdx, [rel gRseqBase]
  mov [rsp + %1 + 40], rdx
%ifdef KRAKEN_RSEQ_SELFTEST
  ; RSEQ_SELFTEST's (d') log, every rewind (interrupt, pass, drive): per
  ; CPU (gRseqTestLog, 2048 bytes each, the first RSEQ_TEST_CPUS), the
  ; count, the rewinds whose frame rip (read back) is not restart_i, and
  ; a ring of 64 (rip before, rip after) pairs that the self-test checks
  ; with its own bisect (rseq_selftest_x64.cc). rdx and r9 are free here.
  mov r9d, [gs:CPU_INDEX]
  cmp r9d, RSEQ_TEST_CPUS
  jae %%log_done
  shl r9, 11
  lea rdx, [rel gRseqTestLog]
  add r9, rdx
  inc qword [r9]
  push rcx
  mov rdx, [rsp + %1 + 48]
  mov rcx, [r10 + RSEQ_E_RESTART]
  add rcx, [rel gRseqBase]
  cmp rdx, rcx
  je %%log_ring
  inc qword [r9 + 8]
%%log_ring:
  mov rcx, [r9 + 16]
  inc qword [r9 + 16]
  and ecx, 63
  shl ecx, 4
  mov [r9 + rcx + 32], rax
  mov [r9 + rcx + 40], rdx
  pop rcx
%%log_done:
%endif
%if %4
  inc qword [gs:RSEQ_REWINDS]
  mov rdx, [r10 + RSEQ_E_RESTART]
  add rdx, [rel gRseqBase]
  cmp rdx, [gs:RSEQ_FB_R]
  jne %%new_streak
  inc qword [gs:RSEQ_FB_N]
  jmp %%count
%%new_streak:
  mov [gs:RSEQ_FB_R], rdx
  mov rdx, [r10 + RSEQ_E_COMMIT]
  add rdx, [rel gRseqBase]
  mov [gs:RSEQ_FB_C], rdx
  mov qword [gs:RSEQ_FB_N], 1
%%count:
%ifndef KRAKEN_RSEQ_NEG_NO_FALLBACK
  cmp qword [gs:RSEQ_FB_N], RSEQ_K
  jb %%done
  cmp qword [gs:RSEQ_FB_ACT], 0
  jne %%done
  mov qword [gs:RSEQ_FB_N], 0
  mov qword [gs:RSEQ_FB_DUE], 1
  mov rdx, [gs:CPU_CURRENT]
  mov [gs:RSEQ_FB_T], rdx
%endif
%else
  inc qword [gs:RSEQ_DRIVE_HITS]
%endif
  jmp %%done
%%at_restart:
  cmp rax, [gs:RSEQ_FB_R]
  jb %%out
  cmp rax, [gs:RSEQ_FB_C]
  jb %%done
%%out:
  mov qword [gs:RSEQ_FB_N], 0
%%done:
  pop r11
  pop r10
  pop r9
  pop r8
  pop rdx
  jmp %3
%endmacro

; RSEQ_KWIN slot, kslow, back, streak: RSEQ_REWIND's out-of-line block for
; the allocation routine's window (alloc_fast_x64.asm, SccRtAllocFast; its .r, .s,
; .c and exit in gAllocFastWin), rax the rip, .r <= rax < .c. A rip in
; [.s, .c) is counted (rseq_kwin) and sent to the window's exit
; (gAllocFastWin[3]), which goes to SccRtAlloc: nothing in the window has
; been written, and SccRtAlloc makes every test again with interrupts
; masked, so the allocation completes there. A rip in [.r, .s) is not
; moved. Either way the rewind streak ends (rseq_fb_n := 0), as at any entry
; outside a table's span: this window never joins the streak or a pass.
; With streak = 0 (a drive's #DB) a hit is also counted in rseq_drive_hits
; (want 0: the drive's stops exclude windows). Saves rdx; the rip slot is 8
; further. RSEQ_NEG=no_kernel_window: a rip in [.s, .c) is counted, not
; moved. RSEQ_KWIN_CLAMP (test only): lim := cur first, at every hit.
%macro RSEQ_KWIN 4
%2:
  mov qword [gs:RSEQ_FB_N], 0
  cmp rax, [rel gAllocFastWin + 8]
  jb %3
  inc qword [gs:RSEQ_KWIN]
%ifdef KRAKEN_RSEQ_KWIN_CLAMP
  ; RSEQ_KWIN_CLAMP=1 (build.sh, test only): lim := cur in this CPU's block, as ClampFn stores it, at every
  ; hit, so the window's hazard happens each time (Q-POS, Q-NEG). lim stays there until the CPU's next
  ; AllocLimSet (a refill), so its fast path goes to .slow until then. rax is not used again on this path.
  push rdx
  mov rdx, [gs:30h]
  mov rax, [rdx]
  mov [rdx + 8], rax
  pop rdx
%endif
%if %4 == 0
  inc qword [gs:RSEQ_DRIVE_HITS]
%endif
%ifndef KRAKEN_RSEQ_NEG_NO_KERNEL_WINDOW
  push rdx
  mov rdx, [rel gAllocFastWin + 24]
  mov [rsp + %1 + 8], rdx
  pop rdx
%endif
  jmp %3
%endmacro

; DF: an interrupt gate does not clear it, and the convention wants it clear
; on entry to a function; iretq restores the interrupted code's RFLAGS.
isr_standard_stub:
  sub rsp, 8           ; the pad
  push rax
  push rcx
  ; Rule L, G-i: an interrupt that woke this CPU from its idle wait
  ; (IdleStiHltCli, ord_x64.asm, which set tlb_seen's bit 63) runs the idle
  ; exit before any handler: out of line, after the iretq. Every vector from
  ; 32 up enters here; vectors 0-31 go to isr_stub, which does not return.
  bt qword [gs:TLB_SEEN], 63
  jc .tlb_idle_exit
.tlb_idle_back:
  ; The rewind, at an interrupt: before any handler and before the preemption
  ; check, so that no handler runs while this CPU's thread has a window
  ; open and a saved rip is never inside one. The rip is at [rsp + 0x20]
  ; (rcx, rax, the pad, the vector). RSEQ_NEG=late: after the EOI instead.
%ifndef KRAKEN_RSEQ_NEG_LATE
  RSEQ_REWIND 0x20, .rseq_slow, .rseq_back, .rseq_kslow
%endif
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
%ifdef KRAKEN_RSEQ_SELFTEST
  ; RSEQ_SELFTEST's check (c): the interrupted rip as the handlers see it
  ; (rewound, or not: RSEQ_NEG=late, no_rewind), published in this CPU's
  ; log word 3 for InterruptStub's hook (rseq_selftest_x64.h). rcx is the
  ; vector; rax and rdx are saved above.
  mov eax, [gs:CPU_INDEX]
  cmp eax, RSEQ_TEST_CPUS
  jae .rseq_test_rip_done
  shl rax, 11
  lea rdx, [rel gRseqTestLog]
  add rax, rdx
  mov rdx, [rsp + 200]
  mov [rax + 24], rdx
.rseq_test_rip_done:
%endif
  call InterruptStub
  ; The EOI (SDM Vol. 3A 13.8.5) when InterruptStub returned true (al), as
  ; gX2apic says: the xAPIC EOI register, Cpu::lapic ([gs:24]) + 0B0h, := 0
  ; (one MOV); or the x2APIC EOI MSR 80Bh := 0 (one WRMSR; 13.12.1.2).
  ; stub_x64.cc static_asserts the offsets. rax, rcx, rdx and r11 are the
  ; interrupted code's again below (popped).
  test al, al
  jz .eoi_done
  cmp byte [rel gX2apic], 0
  jne .eoi_x2apic      ; out of line, after the iretq; it comes back here
  mov r11, [gs:24]
  mov dword [r11 + 0xB0], 0
.eoi_done:
%ifdef KRAKEN_RSEQ_NEG_LATE
  RSEQ_REWIND 200, .rseq_slow, .rseq_back, .rseq_kslow
%endif
  ; The wake work: nonzero if this CPU's local wake stack (Cpu::wake_head) or
  ; its remote wake list (Cpu::wake_remote) is non-empty. Two MOV loads with
  ; interrupts masked (an interrupt gate), after InterruptStub and the EOI
  ; (whose x2APIC arm clobbers rdx):
  ; - wake_head is pushed only by this CPU: by thread code with interrupts
  ;   masked, or by the handlers InterruptStub ran. Those have returned, so
  ;   no handler push can come after this load, and every push this
  ;   interrupt end can drain is before it (program order).
  ; - wake_remote is pushed by other CPUs, each push followed by its wake IPI
  ;   (ThreadUnparkRemote: SendIpi after WakePushRemote; DrainRemote clears
  ;   ipi_pending before its take). A push this load misses has an IPI still
  ;   to come, whose interrupt end loads it again. This CPU's own pushes there
  ;   (ThreadUnparkRemote's home == this CPU branch) are as wake_head's.
  ; The value is only a hint to drain; DrainWakes takes both lists with its
  ; own exchanges. ThreadPreemptCheck's early return (no running thread)
  ; and its stop test come after these loads; they read neither word.
  mov rdx, [gs:CPU_WAKE_HEAD]
  or rdx, [gs:CPU_WAKE_REMOTE]
  ; - hand_remote (spawn placement's hand-over list) is pushed by other CPUs
  ;   as wake_remote is, each push followed by its wake IPI (SpawnHandOver).
  or rdx, [gs:CPU_HAND_REMOTE]
  lea rcx, [rsp + 200] ; the CPU's frame: past the shadow space (32), the
                       ; xmm area (0x60), 7 registers, the pad and the vector
%ifdef KRAKEN_DRIVE_POLICY
  mov r8, rbp          ; the interrupted rbp (callee-saved, so still the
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
  cmp qword [gs:RSEQ_FB_DUE], 0
  jne .rseq_pass       ; out of line, below; it ends in the iretq
  iretq
; The x2APIC EOI (above): MSR 80Bh := 0, then back.
.eoi_x2apic:
  mov ecx, 0x80B
  xor eax, eax
  xor edx, edx
  wrmsr
  jmp .eoi_done
; Rule L's idle exit (above; as IdleStiHltCli's, ord_x64.asm): bit 63 := 0
; with XCHG (locked: before the generation load), then the gate. rax and
; rcx are saved above.
.tlb_idle_exit:
  mov rax, [gs:TLB_SEEN]
  btr rax, 63
  xchg [gs:TLB_SEEN], rax
  mov rax, [gTlbGen]
  cmp rax, [gs:TLB_SEEN]
  je .tlb_idle_back
  mov rcx, cr3
%ifndef KRAKEN_TLB_NEG_NO_FLUSH  ; TLB_NEG=no_flush (build.sh): the mark stored, no flush
%ifndef KRAKEN_TLB_NEG_IDLE_NO_EXIT  ; TLB_NEG=idle_no_exit (build.sh): the idle exit's mark stored, no reload
  mov cr3, rcx
%endif
%endif
  mov [gs:TLB_SEEN], rax
  jmp .tlb_idle_back
%ifdef KRAKEN_RSEQ_NEG_LATE
  RSEQ_SLOW 200, .rseq_slow, .rseq_back, 1
  RSEQ_KWIN 200, .rseq_kslow, .rseq_back, 1
%else
  RSEQ_SLOW 0x20, .rseq_slow, .rseq_back, 1
  RSEQ_KWIN 0x20, .rseq_kslow, .rseq_back, 1
%endif
; The fallback pass, on the iretq path only, every register the
; interrupted code's: due (the slow block above), for the thread still
; running here (rseq_fb_t; RSEQ_NEG=fb_wrong_thread: not tested) and the
; frame's rip at that window's R. Then CR8 := 14, which holds back the
; timer at 32, the IPIs and every device vector, but not 0xF0 (class 15);
; the LVT timer's vector := 0xF0 (RseqLvtVector; RSEQ_NEG=fb_timer_32:
; kept at 32, so the pass never ends); the one-shot at now + L
; (ThreadTimerArm, before rseq_fb_act is set, which would make it return);
; rseq_fb_act := 1. MOV CR8 is not serializing, IRETQ is (SDM Vol. 3A
; 10.3), so the mask holds before R runs. With gTimerMode 0 (a tick build)
; no pass: counted in rseq_fb_skipped.
.rseq_pass:
  push rax
  push rcx
  push rdx
  push r8
  mov qword [gs:RSEQ_FB_DUE], 0
%ifndef KRAKEN_RSEQ_NEG_FB_WRONG_THREAD
  mov rax, [gs:CPU_CURRENT]
  cmp rax, [gs:RSEQ_FB_T]
  jne .rseq_pass_end
%endif
  mov rax, [rsp + 32]  ; the frame's rip
  cmp rax, [gs:RSEQ_FB_R]
  jne .rseq_pass_end
  cmp dword [rel gTimerMode], 0
  jne .rseq_pass_go
  inc qword [gs:RSEQ_FB_SKIPPED]
  jmp .rseq_pass_end
.rseq_pass_go:
  mov eax, RSEQ_TPR_PASS
  mov cr8, rax
%ifndef KRAKEN_RSEQ_NEG_FB_TIMER_32
  mov edx, RSEQ_FB_VECTOR
  call RseqLvtVector
%endif
  mov rax, [gs:RSEQ_FB_L]
  test rax, rax
  jnz .rseq_pass_l
  mov eax, RSEQ_L_MIN
  mov [gs:RSEQ_FB_L], rax
.rseq_pass_l:
  imul rax, [rel gTicksPerUsec]
  mov r8, rax
  rdtsc
  shl rdx, 32
  or rax, rdx
  lea rcx, [rax + r8]
  call ThreadTimerArm  ; rcx: the deadline; uses rax, rcx, rdx, r8
  mov qword [gs:RSEQ_FB_ACT], 1
  inc qword [gs:RSEQ_FB]
%ifdef KRAKEN_RSEQ_SELFTEST
  ; RSEQ_SELFTEST: the pass's start (TSC) in this CPU's log word 133, for
  ; the held-back interval RseqFbEntry bins; then, when gRseqTestFbDelay
  ; is not 0, that many TSC ticks spun here with interrupts masked, past
  ; the pass's deadline: a CPU that stops (a descheduled vCPU) between the
  ; arm and R (rseq_selftest_x64.cc, the forced-pending row).
  mov ecx, [gs:CPU_INDEX]
  cmp ecx, RSEQ_TEST_CPUS
  jae .rseq_test_pass_done
  shl ecx, 11
  lea r8, [rel gRseqTestLog]
  add r8, rcx
  rdtsc
  shl rdx, 32
  or rax, rdx
  mov [r8 + 133 * 8], rax
  ; and the pass's length L (us) in a ring of 16 (words 200-215, count in
  ; word 216): the 2 -> 4 -> 8 escalation, pass by pass.
  mov rcx, [r8 + 216 * 8]
  inc qword [r8 + 216 * 8]
  and ecx, 15
  mov rdx, [gs:RSEQ_FB_L]
  mov [r8 + 200 * 8 + rcx * 8], rdx
  mov rcx, [rel gRseqTestFbDelay]
  test rcx, rcx
  jz .rseq_test_pass_done
  add rcx, rax
.rseq_test_spin:
  pause
  rdtsc
  shl rdx, 32
  or rax, rdx
  cmp rax, rcx
  jb .rseq_test_spin
.rseq_test_pass_done:
%endif
.rseq_pass_end:
  pop r8
  pop rdx
  pop rcx
  pop rax
  iretq

; RseqLvtVector(edx: vector): the LVT timer entry's vector field (bits 7:0)
; := dl, the rest (the mode, bits 18:17, and the mask, bit 16) read and
; written back as it is. xAPIC: Cpu::lapic ([gs:24]) + 320h, one 32-bit
; load and one store, then MFENCE, which orders the store before a later
; WRMSR of IA32_TSC_DEADLINE (SDM Vol. 3A 13.5.4.1; as XapicLvtTscDeadline,
; stub_x64.cc). x2APIC: MSR 832h, RDMSR and WRMSR (a WRMSR of the LVT is
; ordered before a later WRMSR of the deadline without a fence, 13.5.4.1).
; Uses rax, rcx, rdx, r8.
RseqLvtVector:
  cmp byte [rel gX2apic], 0
  jne .x2apic
  mov r8, [gs:24]
  mov eax, [r8 + 0x320]
  mov al, dl
  mov [r8 + 0x320], eax
  mfence
  ret
.x2apic:
  mov r8d, edx
  mov ecx, 0x832
  rdmsr
  mov al, r8b
  xor edx, edx
  wrmsr
  ret

; The fallback's vector (0xF0, RSEQ_FB_VECTOR; the IDT's entry 240,
; stub_x64.cc; IST 1): the pass's end. LVT timer vector := 32, rseq_fb_act
; := 0; an overrun (the frame's rip still in the streak's window
; [rseq_fb_r, rseq_fb_c)) is counted and doubles the next pass's length (up
; to RSEQ_L_MAX), a pass that ended outside it sets it back to RSEQ_L_MIN;
; CR8 := 0 (RSEQ_NEG=fb_no_restore: left at 14). Then it enters the
; interrupt path as vector 32, the timer's: the rewind, InterruptStub
; (vector 32 returns true: the EOI, which clears 0xF0's in-service bit, the
; highest set), the deadline queue's expiry and re-arm, the preemption
; check, which also sees a wake a kick in the pass pushed (ThreadWakeKick
; fires the one-shot, so 0xF0, at once). IF stays 0 until the iretq.
; RSEQ_NEG=fb_kick_lost: the EOI and the iretq here instead.
        global RseqFbEntry
RseqFbEntry:
  push rax
  push rcx
  push rdx
  push r8
  mov edx, 32
  call RseqLvtVector
  mov qword [gs:RSEQ_FB_ACT], 0
%ifdef KRAKEN_RSEQ_SELFTEST
  ; RSEQ_SELFTEST: the held-back interval (TSC now minus the pass's start,
  ; log word 133): count (word 135), max (134) and a log2 histogram (words
  ; 136-199) in this CPU's log.
  mov ecx, [gs:CPU_INDEX]
  cmp ecx, RSEQ_TEST_CPUS
  jae .test_held_done
  shl ecx, 11
  lea r8, [rel gRseqTestLog]
  add r8, rcx
  rdtsc
  shl rdx, 32
  or rax, rdx
  sub rax, [r8 + 133 * 8]
  inc qword [r8 + 135 * 8]
  cmp rax, [r8 + 134 * 8]
  jbe .test_held_bin
  mov [r8 + 134 * 8], rax
.test_held_bin:
  bsr rcx, rax
  jnz .test_held_log
  xor ecx, ecx
.test_held_log:
  inc qword [r8 + 136 * 8 + rcx * 8]
.test_held_done:
%endif
  mov rax, [rsp + 32]  ; the frame's rip
  mov rcx, [gs:RSEQ_FB_L]
  cmp rax, [gs:RSEQ_FB_R]
  jb .in_time
  cmp rax, [gs:RSEQ_FB_C]
  jae .in_time
  inc qword [gs:RSEQ_FB_OVERRUN]
  add rcx, rcx
  cmp rcx, RSEQ_L_MAX
  jbe .length
  mov ecx, RSEQ_L_MAX
  jmp .length
.in_time:
  mov ecx, RSEQ_L_MIN
.length:
  mov [gs:RSEQ_FB_L], rcx
%ifndef KRAKEN_RSEQ_NEG_FB_NO_RESTORE
  xor eax, eax
  mov cr8, rax
%endif
%ifdef KRAKEN_RSEQ_NEG_FB_KICK_LOST
  cmp byte [rel gX2apic], 0
  jne .eoi_x2apic
  mov r8, [gs:24]
  mov dword [r8 + 0xB0], 0
  jmp .eoi_done
.eoi_x2apic:
  mov ecx, 0x80B
  xor eax, eax
  xor edx, edx
  wrmsr
.eoi_done:
  pop r8
  pop rdx
  pop rcx
  pop rax
  iretq
%else
  pop r8
  pop rdx
  pop rcx
  pop rax
  push qword 32
  jmp isr_standard_stub
%endif


; IrqDispatch(rcx: vector) -> al: 1 if a handler ran, 0 if none is
; registered (irq_x64.h), Microsoft convention; called by InterruptStub with
; IF = 0. The entry is this CPU's registry's (Cpu::irq_table, gs:IRQ_TABLE;
; irq_x64.h, IrqSpace) [vector & 0xFF], 32 bytes: handler +0,
; env +8, count +16 (static_assert in irq_x64.cc). One MOV reads the
; handler; env is read after it, so a registration published by
; IrqAllocate's handler store (written last) is seen whole: reads are not
; reordered with other reads, nor writes with other writes (SDM Vol. 3A
; 11.2.2). The count is a statistic, bumped with a plain unlocked INC: a
; vector is delivered to one CPU at a time (its MSI or IRTE target), and a
; count two CPUs bump at once while a line moves may lose one, as before
; this was assembler; IrqPrintCounts and the self-tests read it, nothing
; else. The storm hook (LINE_STORM_LIMIT builds) runs after the count and
; before the handler. rsp = 8 (mod 16) at entry; the frame makes it 0 at
; each call, with the 32-byte home area.
%ifdef KRAKEN_LINE_STORM_LIMIT
%define IRQ_DISPATCH_FRAME 0x38
        extern LineStormCount
%else
%define IRQ_DISPATCH_FRAME 0x28
%endif
IRQ_TABLE equ 792          ; Cpu::irq_table (static_assert in irq_x64.cc)
        global IrqDispatch
IrqDispatch:
  movzx eax, cl
  shl eax, 5
  mov rdx, [gs:IRQ_TABLE]
  add rdx, rax                     ; rdx = the entry
  mov rax, [rdx]                   ; handler
  test rax, rax
  jz .none
  inc qword [rdx + 16]             ; count (unlocked, see above)
  sub rsp, IRQ_DISPATCH_FRAME
%ifdef KRAKEN_LINE_STORM_LIMIT
  mov [rsp + 0x20], rcx
  mov [rsp + 0x28], rax
  mov [rsp + 0x30], rdx
  call LineStormCount              ; rcx = vector
  mov rcx, [rsp + 0x20]
  mov rax, [rsp + 0x28]
  mov rdx, [rsp + 0x30]
%endif
  mov r8, rcx                      ; vector
  mov rcx, rax                     ; handler
  mov rdx, [rdx + 8]               ; env
  call IrqCallHandler
  add rsp, IRQ_DISPATCH_FRAME
  mov eax, 1
  ret
.none:
  xor eax, eax
  ret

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
; Lines are taken on every CPU, so the area and the saved
; rsp are this CPU's: the record gLineCpu + 64 * Cpu::index (gs:36), one
; 64-byte line per CPU (no two CPUs write one line), its area's address
; at +0 (line_x64.cc fills it, LineCpusSetup), the saved rsp at +8 and
; the running slot at +16: set to the slot just before the call, 0 just
; after it, never set when code is 0, so a heal on this CPU's interrupt
; stack finds the line it runs for (heal_x64.h, kLineCpuSlot). Handlers
; still do not nest on one CPU. The record's address is computed again
; after the call: the handler may change r13 and r14.
%macro LINE_CPU 0
  mov r13d, [gs:36]        ; Cpu::index
  shl r13, 6               ; kLineCpuStride (heal_x64.h)
  lea r14, [gLineCpu]
  add r13, r14
%endmacro
%define LINE_XSAVE [r13]
%define LINE_SAVED_RSP [r13 + 8]
%define LINE_SLOT [r13 + 16]
        global LineEntry
LineEntry:
  push rbx
  push rbp
  push r12
  push r13
  push r14
  push r15
  mov r12, rdi
  LINE_CPU
  mov rbx, LINE_XSAVE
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
  mov LINE_SLOT, r12       ; the running slot, for a heal in the handler
  mov LINE_SAVED_RSP, rsp
  and rsp, -16
  cld
  call rax
  LINE_CPU
  mov qword LINE_SLOT, 0
  mov rsp, LINE_SAVED_RSP
.restore:
  mov rbx, LINE_XSAVE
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

; LineXchgClosure(rdi: closure, rsi: code, rdx: env, rcx: old) -> rax,
; System V: one locked exchange of a line slot's closure, every writer's.
; Interrupts are masked for the whole routine (pushfq; cli ... popfq), so
; the loss bound holds whatever the caller's IF. The pair is read with one
; aligned 16-byte load, then `lock cmpxchg16b` expecting it; a loss reloads
; the current pair (cmpxchg16b's own load) and tries again. A loss means
; the root walk recoloured the env (MarkKernelRoots), and at most one walk
; overlaps a masked span: each walk is bracketed by rounds this CPU must ack,
; so 3 attempts are enough. On a
; win old[0..1] := the pair replaced and rax := the attempts taken (1-3); on
; a third loss nothing is written and rax := 0 (line_x64.h's LineXchg turns
; it into a PANIC). LINE_XCHG_DRILL=N (a test build): before each of the
; first N attempts the routine itself recolours the env as the walk would
; (one cmpxchg16b toggling bit 44), so that attempt loses.
        global LineXchgClosure
LineXchgClosure:
  push rbx
  pushfq
  cli
  mov r8, rcx
  mov r9, rdx
  mov r10d, 3
%ifdef KRAKEN_LINE_XCHG_DRILL
  mov r11d, KRAKEN_LINE_XCHG_DRILL
%endif
  movdqa xmm0, [rdi]
  movq rax, xmm0
  punpckhqdq xmm0, xmm0
  movq rdx, xmm0
.try:
%ifdef KRAKEN_LINE_XCHG_DRILL
  test r11d, r11d
  jz .nodrill
  dec r11d
  mov rbx, rax
  mov rcx, rdx
  btc rcx, 44
  lock cmpxchg16b [rdi]
.nodrill:
%endif
  mov rbx, rsi
  mov rcx, r9
  lock cmpxchg16b [rdi]
  je .won
  dec r10d
  jnz .try
  popfq
  pop rbx
  xor eax, eax
  ret
.won:
  mov [r8], rax
  mov [r8 + 8], rdx
  popfq
  pop rbx
  mov eax, 4
  sub eax, r10d
  ret

%ifdef KRAKEN_DRIVE_POLICY
; The drive (thread_x64.cc, "The drive"): Cpu::drive_active and
; Cpu::drive_dr7 (static_asserts there).
DRIVE_ACTIVE equ 1024
DRIVE_DR7 equ 1032
        global DriveDbEntry
        extern DriveStop
%ifdef KRAKEN_DRIVE_C3
        extern DriveDb
%endif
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
  ; The rewind at a drive stop, as at an interrupt, so that the tail's save is
  ; never inside a window; a hit is counted (rseq_drive_hits), since the
  ; drive's stops exclude windows (thread_x64.cc).
  RSEQ_REWIND 0x20, .rseq_slow, .rseq_back, .rseq_kslow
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
%ifdef KRAKEN_DRIVE_C3
  call DriveDb         ; a step or a stop (DR6), thread_x64.cc
%else
  call DriveStop
%endif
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
  RSEQ_SLOW 0x20, .rseq_slow, .rseq_back, 0
  RSEQ_KWIN 0x20, .rseq_kslow, .rseq_back, 0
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
  ISR_ERR 14       ; #PF Page fault - Fault: never resolved, a trap (no fault commits a page)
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

; DmarQiPost(rdi: const QiPost*), System V (dmar_x64.cc, SubmitEntry): one
; submission to a VT-d invalidation queue, as these instructions in this
; order. QP_* are QiPost's offsets (static_asserts in dmar_x64.cc).
;  1. If QP_IRTE is not 0: the interrupt remapping entry (QP_LO, QP_HI) with
;     one MOVDQA, a 16-byte store that is single-copy atomic on a processor
;     with AVX when aligned (SDM Vol. 3A 11.1.1; boot refuses a machine
;     without AVX); the table is one page of 16-byte entries, so the address
;     is aligned. The unit reads an entry in one access and software may
;     change it atomically (VT-d 5.1.4), so the unit sees the old entry or
;     the new one. Then, if QP_FLUSH (the unit does not snoop, ECAP.C = 0),
;     CLFLUSH of its line, which writes it back to memory (Vol. 2A CLFLUSH);
;     no write is reordered with a CLFLUSH (Vol. 3A 11.2.2).
;  2. The status word := 0, and the QP_N descriptors (QP_ESZ bytes each,
;     from QP_DESC) into the ring at QP_OFF, wrapping at QP_RBYTES, all as
;     general-register stores, right for any memory type of the ring (UC
;     needs general-register accesses, Vol. 3A 14.3 note). The unit's reads
;     of the queue and of the status word always snoop (VT-d 11.4.3, C).
;  3. MFENCE: every load and store before it, of any memory type, is
;     globally visible before any after it (Vol. 2B MFENCE), and no
;     CLFLUSH passes an earlier MFENCE nor a later one an earlier CLFLUSH
;     (Vol. 3A 11.2.2; Vol. 2A CLFLUSH): the entry, its write-back, the
;     status reset and the descriptors before the tail.
;  4. The tail: one 8-byte general-register store to the register at
;     QP_IQT. The unit fetches descriptors only up to the tail (VT-d 6.5.2).
QP_IRTE   equ 0
QP_LO     equ 8
QP_HI     equ 16
QP_FLUSH  equ 24
QP_STATUS equ 32
QP_RING   equ 40
QP_OFF    equ 48
QP_ESZ    equ 56
QP_RBYTES equ 64
QP_N      equ 72
QP_DESC   equ 80
QP_IQT    equ 88
QP_QT     equ 96
        global DmarQiPost
DmarQiPost:
  mov rax, [rdi + QP_IRTE]
  test rax, rax
  jz .ring
  movq xmm0, [rdi + QP_LO]
  movq xmm1, [rdi + QP_HI]
  punpcklqdq xmm0, xmm1
  movdqa [rax], xmm0
  cmp qword [rdi + QP_FLUSH], 0
  je .ring
  clflush [rax]
.ring:
  mov rax, [rdi + QP_STATUS]
  mov dword [rax], 0
  mov r8, [rdi + QP_RING]
  mov r9, [rdi + QP_OFF]
  mov r10, [rdi + QP_DESC]
  mov rcx, [rdi + QP_N]
  mov r11, [rdi + QP_RBYTES]
  dec r11
.next:
  mov rsi, [rdi + QP_ESZ]
.word:
  mov rdx, [r10]
  mov [r8 + r9], rdx
  add r10, 8
  add r9, 8
  sub rsi, 8
  jnz .word
  and r9, r11
  dec rcx
  jnz .next
  mfence
  mov rax, [rdi + QP_QT]
  mov rdx, [rdi + QP_IQT]
  mov [rdx], rax
  ret

; DmarQiSeen(rdi: status word, esi: value), System V: eax := 1 if the word
; (written by the unit's invalidation wait, VT-d 6.5.2.8, reported only after
; the descriptors ahead of it completed, 6.5.2.11) holds the value, else 0.
; On 1, MFENCE before returning: no load or store after it, of any memory
; type, is globally visible before the read that saw the value (Vol. 2B
; MFENCE), so whatever the caller does next follows the completion.
        global DmarQiSeen
DmarQiSeen:
  mov eax, [rdi]
  cmp eax, esi
  jne .no
  mfence
  mov eax, 1
  ret
.no:
  xor eax, eax
  ret

; DMA remapping table and register accesses (dmar_x64.cc), System V, each
; one instruction of the kind its argument needs (DMA remapping design:
; no C++ access stands for any of them):
;  DmarStore8(rdi: entry, rsi: value, edx: flush): one aligned 8-byte
;    general-register store (single-copy atomic, SDM Vol. 3A 11.1.1), then,
;    if flush (the unit does not snoop, ECAP.C = 0), CLFLUSH of its line.
;  DmarStore16(rdi: entry, rsi: low, rdx: high, ecx: flush): the 16 bytes in
;    one aligned MOVDQA (atomic on a processor with AVX, 11.1.1; boot
;    requires AVX), then CLFLUSH if flush. The unit reads 64- and 128-bit
;    entries in one access (VT-d 9), so it sees the old entry or the new one.
;  DmarZeroFlushPage(rdi: page, esi: flush): for each of the page's 64
;    lines, eight 8-byte general-register stores of 0, then, if flush,
;    CLFLUSH of the line: every fresh table page is zeroed here, whatever
;    the unit snoops, its stores ordered before the CLFLUSH in this routine
;    (no string operation: those are an exception to the write-order rule,
;    11.2.2).
;  DmarRegW32/DmarRegW64(rdi: register, esi/rsi: value): one
;    general-register store (uncached registers need general-register
;    accesses, Vol. 3A 14.3 note).
;  DmarRegHandW32/DmarRegHandW64(rdi: register, esi/rsi: value, edx:
;    flush): the same store, preceded by MFENCE if flush: a register write
;    that hands a unit which does not snoop (ECAP.C = 0) tables just
;    flushed (SRTP, SIRTP, TE on, IRE on, WBF, a context-cache or IOTLB
;    invalidation). The ordering rules below are stated for software on the
;    processor (Vol. 3A 11.2.2: CLFLUSH's execution is ordered with later
;    writes); nothing there says a flushed line has reached memory before a
;    later uncached write reaches an agent that does not snoop, while MFENCE
;    makes every earlier load, store and CLFLUSH globally visible first
;    (Vol. 2B MFENCE). One per hand-over, on a unit with C = 0 only.
;  DmarRegR32/DmarRegR64(rdi: register): one general-register load.
; Otherwise no fence: writes are carried out in program order whatever the memory
; type (Vol. 3A 14.10; 11.2.2), a CLFLUSH is ordered with later writes
; (Vol. 2A CLFLUSH; 11.2.2), later reads and writes are not reordered with
; an older read (11.2.2), and each CLFLUSH here follows a store that follows
; every older read. Table pages are write-back (or UC, WT or WP: boot refuses
; a write-combining MTRR over them, CheckMtrrs); registers are UC.
        global DmarStore8
DmarStore8:
  mov [rdi], rsi
  test edx, edx
  jz .done
  clflush [rdi]
.done:
  ret
        global DmarStore16
DmarStore16:
  movq xmm0, rsi
  movq xmm1, rdx
  punpcklqdq xmm0, xmm1
  movdqa [rdi], xmm0
  test ecx, ecx
  jz .done
  clflush [rdi]
.done:
  ret
        global DmarZeroFlushPage
DmarZeroFlushPage:
  lea rax, [rdi + 4096]
  xor edx, edx
.line:
  mov [rdi], rdx
  mov [rdi + 8], rdx
  mov [rdi + 16], rdx
  mov [rdi + 24], rdx
  mov [rdi + 32], rdx
  mov [rdi + 40], rdx
  mov [rdi + 48], rdx
  mov [rdi + 56], rdx
  test esi, esi
  jz .next
  clflush [rdi]
.next:
  add rdi, 64
  cmp rdi, rax
  jb .line
  ret
        global DmarRegW32
DmarRegW32:
  mov [rdi], esi
  ret
        global DmarRegW64
DmarRegW64:
  mov [rdi], rsi
  ret
        global DmarRegHandW32
DmarRegHandW32:
  test edx, edx
  jz .store
  mfence
.store:
  mov [rdi], esi
  ret
        global DmarRegHandW64
DmarRegHandW64:
  test edx, edx
  jz .store
  mfence
.store:
  mov [rdi], rsi
  ret
        global DmarRegR32
DmarRegR32:
  mov eax, [rdi]
  ret
        global DmarRegR64
DmarRegR64:
  mov rax, [rdi]
  ret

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
; Each CPU's LineEntry record, by dense index (kMaxCpus, x64.h,
; is 256), 64 bytes each: its XSAVE area's address, the handler's saved
; rsp, the running slot, then padding to the line. The BSP's (index 0)
; holds gLineXsaveArea from the start; LineCpusSetup (line_x64.cc) fills
; the APs' before they start.
        section .data
        align 64
        global gLineCpu
gLineCpu: dq gLineXsaveArea, 0
        times 8 * 256 - 2 dq 0
; The line slots' base and count, published once before the first line
; (line_x64.cc) and read by the heal to bound a running slot it loads.
        global gLineSlotsBase
        global gLineSlotsCount
gLineSlotsBase: dq 0
gLineSlotsCount: dq 0

%ifdef KRAKEN_RSEQ_SELFTEST
; RSEQ_SELFTEST=1 (build.sh): the offsets this file uses, for the layout
; row that compares them with offsetof (rseq_selftest_x64.cc): the Cpu
; words RSEQ_*, an entry's fields RSEQ_E_*, CPU_CURRENT, CPU_INDEX, and
; DRIVE_ACTIVE, DRIVE_DR7 (0, 0 without DRIVE_POLICY). Then the (d') log
; (RSEQ_SLOW).
        section .data
        align 8
        global gRseqAsmOffsets
gRseqAsmOffsets:
  dq RSEQ_FB_R, RSEQ_FB_C, RSEQ_FB_N, RSEQ_FB_DUE, RSEQ_FB_T, RSEQ_FB_ACT, RSEQ_FB_L, RSEQ_REWINDS
  dq RSEQ_FB, RSEQ_FB_OVERRUN, RSEQ_FB_SKIPPED, RSEQ_DRIVE_HITS
  dq RSEQ_E_RESTART, RSEQ_E_START, RSEQ_E_COMMIT, RSEQ_E_FAIL, RSEQ_E_KIND, CPU_CURRENT, CPU_INDEX
%ifdef KRAKEN_DRIVE_POLICY
  dq DRIVE_ACTIVE, DRIVE_DR7
%else
  dq 0, 0
%endif
        global gRseqTestFbDelay
gRseqTestFbDelay: dq 0     ; TSC ticks spun at a pass's start (the forced-pending row)
        section .bss align=64
        global gRseqTestLog
gRseqTestLog: resb RSEQ_TEST_CPUS * 2048
%endif
