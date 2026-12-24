; Kraken EFI stub, x86-64: the instructions of the CPUs' cooperation
; (smp_ord_x64.h): the inter-processor interrupt's pending word and send,
; the call mailbox, the publication stores, the counted spin locks and
; unpark (ThreadUnparkTcb). No C++ atomic or inline asm is left at these sites.
; Assembled for every x64 image (build.sh). System V (KRAKEN_SCC_ABI):
; arguments in rdi, rsi, rdx; the result in rax; only rax, rcx, rdx, rsi
; and the argument registers are changed, all caller-saved.
;
; Intel SDM Vol. 3A (253668-090US; cites as in ord_x64.asm):
; - An aligned doubleword or quadword access is atomic (SDM §11.1.1).
;   Every word here is naturally aligned.
; - XCHG with a memory operand is locked (SDM §11.1.2.1, SDM §11.1.2.2);
;   LOCK CMPXCHG and LOCK XADD are locked; locked instructions have one
;   total order (SDM §11.2.2), and reads or writes are not reordered
;   with them (SDM §11.2.2).
; - Writes are not reordered with older reads (SDM §11.2.2) nor with other
;   writes (SDM §11.2.2); a plain MOV store is therefore seen after every
;   earlier access of this CPU.
; - An interrupt is taken only at an instruction boundary; a GS-relative
;   INC or DEC is one instruction, so the CPU whose count it changes is the
;   CPU it runs on for the whole instruction.
; - Local APIC (xAPIC, memory-mapped): ICR high at +0x310, ICR low at
;   +0x300, delivery status bit 12 of the low word (SDM §13.6.1). The fences
;   before the first ICR write order this CPU's earlier stores before the
;   interrupt (SDM §13.12.3 states the rule for x2APIC; kept for both modes).

; The offsets the routines use; smp_ord_x64.h checks each against the C++
; layout (static_assert).
CPU_INDEX       equ 36     ; Cpu::index
CPU_LOCK_DEPTH  equ 80     ; Cpu::lock_depth (was run_reserved[0])
CPU_WAKE_REMOTE equ 88     ; Cpu::wake_remote (was run_reserved[1])
TCB_PERMIT      equ 16     ; SccTcb::permit
TCB_STATE       equ 304    ; SccTcb::state
TCB_WAKE_NEXT   equ 384    ; SccTcb::wake_next
TCB_REMOTE_LINK equ 392    ; SccTcb::remote_link
TCB_CPU_HOME    equ 316    ; SccTcb::cpu_home (dword)
TCB_HEADER_OFF  equ -8     ; the object header, at tcb - 8
TCB_SELF        equ 0      ; SccTcb::self
TCB_SAVED       equ 312    ; SccTcb::saved (dword)
TCB_RQ          equ 320    ; SccTcb::rq, RQ_QWORDS qwords
RQ_QWORDS       equ 8      ; sizeof(RqNode) / 8
THREAD_ALLOCATED equ 1     ; kThreadAllocated
SAVED_NONE      equ 0      ; kSavedNone
THREAD_BLOCKED  equ 5      ; kThreadBlocked
CPU_WAKE_HEAD   equ 96     ; Cpu::wake_head
CPU_RESCHED     equ 104    ; Cpu::resched
CPU_WAKE_PUSHES equ 128    ; Cpu::wake_pushes
CPU_ISR_TOP     equ 16     ; Cpu::isr_stack_top
TCB_BOUND_FLAGS equ 440    ; SccTcb::kernel_spare[3], the bound flags (thread_x64.cc)
WAKE_LISTED     equ 4      ; kWakeListed: on its home's local wake list
TCB_HAND_NEXT   equ 384    ; SccTcb::wake_next, also the hand-over link (below)
CALL_FN         equ 0      ; SmpCall::fn
CALL_A0         equ 8      ; SmpCall::a0 (a1, a2 after it)
CALL_NEXT       equ 32     ; SmpCall::next
CALL_DONE       equ 40     ; SmpCall::done
CALL_R0         equ 48     ; SmpCall::r0 (r1, r2 after it)
TCB_GPR         equ 160    ; SccTcb::gpr[16]
TCB_GPR_RDX     equ 168    ; SccTcb::gprs.rdx
TCB_GPR_RCX     equ 176    ; SccTcb::gprs.rcx
TCB_GPR_RSI     equ 192    ; SccTcb::gprs.rsi
TCB_GPR_RDI     equ 200    ; SccTcb::gprs.rdi
TCB_GPR_RSP     equ 216    ; SccTcb::gprs.rsp
TCB_GPR_R8      equ 224    ; SccTcb::gprs.r8
TCB_GPR_R9      equ 232    ; SccTcb::gprs.r9
TCB_RIP         equ 288    ; SccTcb::rip
TCB_BAD_MASK    equ 48     ; SccTcb::bad_mask
TCB_MXCSR       equ 408    ; SccTcb::mxcsr (dword)
TCB_KERNEL_CODE equ 414    ; SccTcb::kernel_code (word)
SAVED_FULL      equ 2      ; kSavedFull
THREAD_RUNNABLE equ 3      ; kThreadRunnable
SI_RDI          equ 0      ; SpawnInit (smp_ord_x64.h)
SI_RSI          equ 8
SI_RDX          equ 16
SI_RCX          equ 24
SI_R8           equ 32
SI_R9           equ 40
SI_RSP          equ 48
SI_RIP          equ 56
SI_BAD_MASK     equ 64
SI_KERNEL_CODE  equ 72
SI_LIVE         equ 80

        bits    64
        default rel
        section .text
        global Xchg64
        global Cas64
        global OrdStore64
        global Xadd64
        global XapicIpiSend
        global SpinAcquireCounted32
        global SpinReleaseCounted32
        global SpinAcquireCounted64
        global SpinReleaseCounted64
        global OwnerAcquireCounted32
        global PreemptHoldEnter
        global PreemptHoldExit
        global ThreadUnparkTcb
        global SccKabiEntry4
        global SccRtUnpark
        global SlotPublish
        global SlotChunkPublish
        global LfenceRdtsc
        global TscProbeStep
        global TscProbeRound
        global WakePushRemote
        global StackZeroCount
        global PageTakeCommit
        global PageFreeCommit
        global FrameBitLoad
        global RemoteClear
        global IpiPendingClearThenTake
        global Xchg32
        global HandPushRemote
        global SpawnPublish
        global IpiPendingClearThenTake2
        global RemoteWork2
        extern ThreadWakeKick
        extern gSlotWindowBounds
%ifdef KRAKEN_UNIT_CHECKS
        extern SccRtUnparkRefused
%endif
        extern SccRtUnparkFault
        extern ThreadUnparkRemote
        extern gIsrStackBytes

; Xchg64(rdi: p, rsi: v): the old *p; *p := v (XCHG, locked).
Xchg64:
  mov rax, rsi
  xchg [rdi], rax
  ret

; Cas64(rdi: p, rsi: expected, rdx: v): the old *p; *p := v if it was
; expected (LOCK CMPXCHG).
Cas64:
  mov rax, rsi
  lock cmpxchg [rdi], rdx
  ret

; OrdStore64(rdi: p, rsi: v): *p := v (a plain MOV: after every earlier
; access of this CPU).
OrdStore64:
  mov [rdi], rsi
  ret

; Xadd64(rdi: p, rsi: d): the old *p; *p += d (LOCK XADD).
Xadd64:
  mov rax, rsi
  lock xadd [rdi], rax
  ret

; XapicIpiSend(rdi: lapic, esi: icr_high, edx: icr_low): with IF = 0
; inside, MFENCE; LFENCE, wait until the ICR is not busy, ICR high, then
; ICR low (the write that sends), then IF as it was. The wait is the
; plain wait: no bound.
XapicIpiSend:
  pushfq
  pop rax
  cli
  mfence
  lfence
.busy:
  test dword [rdi + 0x300], 0x1000
  jz .send
  pause
  jmp .busy
.send:
  mov [rdi + 0x310], esi
  mov [rdi + 0x300], edx
  test eax, 0x200
  jz .done
  sti
.done:
  ret

; SpinAcquireCounted32(rdi: l): this CPU's lock depth += 1, then returns
; once this CPU changed the dword at l from 0 to 1 (XCHG). The count comes
; first, so no instruction boundary after the winning XCHG sees depth 0.
SpinAcquireCounted32:
  inc qword [gs:CPU_LOCK_DEPTH]
.try:
  mov eax, 1
  xchg [rdi], eax
  test eax, eax
  jz .held
.wait:
  pause
  cmp dword [rdi], 0
  jne .wait
  jmp .try
.held:
  ret

; SpinReleaseCounted32(rdi: l): *l := 0 (MOV), then this CPU's lock depth
; -= 1. The count goes last.
SpinReleaseCounted32:
  mov dword [rdi], 0
  dec qword [gs:CPU_LOCK_DEPTH]
  ret

; SpinAcquireCounted64 / SpinReleaseCounted64: the same on a quadword.
SpinAcquireCounted64:
  inc qword [gs:CPU_LOCK_DEPTH]
.try:
  mov eax, 1
  xchg [rdi], rax
  test rax, rax
  jz .held
.wait:
  pause
  cmp qword [rdi], 0
  jne .wait
  jmp .try
.held:
  ret

SpinReleaseCounted64:
  mov qword [rdi], 0
  dec qword [gs:CPU_LOCK_DEPTH]
  ret

; OwnerAcquireCounted32(rdi: l): this CPU's lock depth += 1, then returns
; once this CPU changed the dword at l from 0 to its index + 1 (LOCK
; CMPXCHG); returns that tag. The index is read after the count, so the
; holder is on this CPU from the read to the release.
OwnerAcquireCounted32:
  inc qword [gs:CPU_LOCK_DEPTH]
  mov esi, [gs:CPU_INDEX]
  inc esi
.try:
  xor eax, eax
  lock cmpxchg [rdi], esi
  jz .held
.wait:
  pause
  cmp dword [rdi], 0
  jne .wait
  jmp .try
.held:
  mov eax, esi
  ret

; PreemptHoldEnter / PreemptHoldExit: this CPU's lock depth += 1 / -= 1
; (a wait that must not be preempted: a call's or a round's).
PreemptHoldEnter:
  inc qword [gs:CPU_LOCK_DEPTH]
  ret

PreemptHoldExit:
  dec qword [gs:CPU_LOCK_DEPTH]
  ret

; LfenceRdtsc(): LFENCE, then the TSC (RDTSC; edx:eax into rax). The
; LFENCE keeps the read from running before every earlier instruction has
; completed locally (Vol. 2B RDTSC, LFENCE), so a stamp taken after an
; acquire or a hold is not taken early.
LfenceRdtsc:
  lfence
  rdtsc
  shl rdx, 32
  or rax, rdx
  ret

; The boot TSC check's probe (stub_x64.cc, CheckTsc and TscProbeAnswer;
; every image). The probe's words (TscProbe, static_asserts there): target
; dword 0 (the asked AP's index + 1), seq dword 4 (the request number), ack
; dword 8 (the answered request), t1 qword 16 (the AP's reading). The BSP
; stores target, then seq; the AP that is the target stores t1, then
; ack = seq. Each side is one routine here, its loads, reading and stores
; in program order: loads are not reordered with other loads, stores not
; with other stores (SDM Vol. 3A §11.2.2).
;
; Every reading is MFENCE; LFENCE; RDTSC; LFENCE (SDM Vol. 2B, RDTSC):
; MFENCE; LFENCE before RDTSC makes it execute only after every earlier
; instruction has executed and every earlier load and store is globally
; visible (so after the request or answer this CPU has seen, and after its
; own stores before); LFENCE after it makes it execute before any later
; instruction, memory accesses included (so the store that publishes a
; request or an answer is made after the reading). rax := the reading;
; rdx changed.
%define TSCP_TARGET 0
%define TSCP_SEQ    4
%define TSCP_ACK    8
%define TSCP_T1     16
%macro TSC_PROBE_READ 0
  mfence
  lfence
  rdtsc
  lfence
  shl rdx, 32
  or rax, rdx
%endmacro

; TscProbeStep(rdi: probe, esi: me, edx: last, rcx: skew) -> the request
; number answered: the AP's one look. Loads seq; if it is not last, loads
; target (after seq); if that is me, takes a reading, stores reading + skew
; (mod 2^64) to t1, then seq to ack, and returns seq. Otherwise returns
; last, having stored nothing.
TscProbeStep:
  mov r8d, [rdi + TSCP_SEQ]
  cmp r8d, edx
  je .same
  cmp [rdi + TSCP_TARGET], esi
  jne .same
  TSC_PROBE_READ
  add rax, rcx
  mov [rdi + TSCP_T1], rax
  mov [rdi + TSCP_ACK], r8d
  mov eax, r8d
  ret
.same:
  mov eax, edx
  ret

; TscProbeRound(rdi: probe, esi: target, edx: seq, rcx: timeout, r8: out)
; -> 1 if the AP answered, else 0: the BSP's one round. Stores target,
; takes the reading t0, stores seq, then loads ack until it is seq (PAUSE
; between loads) or the plain counter (RDTSC) is more than timeout past t0;
; then takes the reading t2 and loads t1. out[0] := t0, out[1] := t1,
; out[2] := t2.
TscProbeRound:
  mov [rdi + TSCP_TARGET], esi
  mov r9d, edx
  TSC_PROBE_READ
  mov r10, rax               ; t0
  mov [rdi + TSCP_SEQ], r9d
  mov r11d, 1
.poll:
  cmp [rdi + TSCP_ACK], r9d
  je .read
  rdtsc
  shl rdx, 32
  or rax, rdx
  sub rax, r10
  cmp rax, rcx
  ja .late
  pause
  jmp .poll
.late:
  xor r11d, r11d
.read:
  TSC_PROBE_READ
  mov [r8 + 16], rax         ; t2
  mov [r8], r10              ; t0
  mov rax, [rdi + TSCP_T1]
  mov [r8 + 8], rax          ; t1
  mov eax, r11d
  ret

; WakePushRemote(rdi: list, rsi: t): pushes t, whose request word it has
; claimed (or, on a forward, still holds), onto the remote list at list:
; t's request word := head | 1 (a plain store), then LOCK CMPXCHG of the
; list head from head to t, again until it holds. The request word's store
; comes before the locked push; the list's owner takes the whole list with
; an exchange and only then reads the words.
WakePushRemote:
  mov rax, [rdi]
.again:
  lea rcx, [rax + 1]
  mov [rsi + TCB_REMOTE_LINK], rcx
  lock cmpxchg [rdi], rsi
  jne .again
  ret

; StackZeroCount(rdi: base, rsi: size, rdx: z): stack_x64.cc StackPoolTake's
; zeroing of a range handed out again and its counts, in one routine.
; [base, base + size) := 0 by REP STOSQ (size a multiple of 8; DF is 0 by
; the ABI), timed by RDTSC before and after; then z, this CPU's ZeroStat
; block (stat_x64.h: only this CPU writes it): ranges += 1, bytes += size,
; ticks += t, each one ADD with a memory destination (as stat_x64.h StatAdd), and
; max_ticks := t if t is larger, the compare and the store with interrupts
; masked (PUSHFQ, CLI ... POPFQ restores IF), so no handler on this CPU
; writes it between them (as stat_x64.h's StatMax). Nothing here orders
; anything for another CPU; a reader sums the blocks with OrdLoad64.
ZS_RANGES       equ 0      ; ZeroStat::ranges (stack_x64.cc static_assert)
ZS_BYTES        equ 8      ; ZeroStat::bytes
ZS_TICKS        equ 16     ; ZeroStat::ticks
ZS_MAX          equ 24     ; ZeroStat::max_ticks
StackZeroCount:
  mov r8, rdx
  mov r9, rsi
  rdtsc
  shl rdx, 32
  or rax, rdx
  mov r10, rax
  mov rcx, r9
  shr rcx, 3
  xor eax, eax
  rep stosq
  rdtsc
  shl rdx, 32
  or rax, rdx
  sub rax, r10
  add qword [r8 + ZS_RANGES], 1
  add [r8 + ZS_BYTES], r9
  add [r8 + ZS_TICKS], rax
  pushfq
  cli
  cmp [r8 + ZS_MAX], rax
  jae .kept
  mov [r8 + ZS_MAX], rax
.kept:
  popfq
  ret

; PageTakeCommit(rdi: p, rsi: w, rdx: bit, rcx: listed) -> the bit's old
; value (page_alloc_x64.cc Take, interrupts off). In order: *listed -1 by
; LOCK DEC when listed is not 0 (the free-pages count, a snapshot others
; read with OrdLoad64); bit `bit` (0-63) of *w set by LOCK BTS, so of two
; CPUs racing on other bits of the word none loses an update (SDM §11.1.2.1);
; if the bit was already set, return 1 with nothing zeroed (the caller
; PANICs); else the page's 512 quadwords := 0 by REP STOSQ (DF 0 by the
; ABI) and return 0. The page is the taker's alone (popped off its own
; cache under IrqOff, or split under the global lock).
PC_HEAD         equ 0      ; PageCache::head (page_alloc_x64.cc static_assert)
PC_COUNT        equ 8      ; PageCache::count (uint32)
PageTakeCommit:
  test rcx, rcx
  jz .bit
  lock dec qword [rcx]
.bit:
  lock bts [rsi], rdx
  jc .was_set
  mov ecx, 512
  xor eax, eax
  rep stosq
  ret
.was_set:
  mov eax, 1
  ret

; PageFreeCommit(rdi: w, rsi: bit, rdx: cache, rcx: pa, r8: listed) -> the
; bit's old value (page_alloc_x64.cc PageFreeChecked, interrupts off). Bit
; `bit` of *w cleared by LOCK BTR: of two frees of one page on two CPUs
; exactly one sees it set. If it was clear, return 0 with nothing changed.
; Else push pa on this CPU's cache with plain stores (pa's first word :=
; head, head := pa, count + 1: only this CPU touches its cache, under
; IrqOff), then *listed +1 by LOCK INC, and return 1: the order of the C++
; this replaces.
PageFreeCommit:
  lock btr [rdi], rsi
  jnc .was_clear
  mov rax, [rdx + PC_HEAD]
  mov [rcx], rax
  mov [rdx + PC_HEAD], rcx
  inc dword [rdx + PC_COUNT]
  lock inc qword [r8]
  mov eax, 1
  ret
.was_clear:
  xor eax, eax
  ret

; FrameBitLoad(rcx: f, rdx: words) -> bit f % 64 of words[f / 64]
; (frame_alloc_x64.cc FrameIsSplit). Microsoft x64, unlike this file's
; other routines (smp_ord_x64.h): only rax and rcx changed. The word is read
; by one MOV load (an aligned quadword: a LOCK OR on another CPU is seen
; whole, SDM §11.1.1).
FrameBitLoad:
  mov rax, rcx
  shr rax, 6
  mov rax, [rdx + rax*8]
  shr rax, cl
  and eax, 1
  ret

; RemoteClear(rdi: t): t's request word := 0 (XCHG, locked), by t's home
; when it applies the request, in the same interrupts-masked section. An
; unpark's claim (LOCK CMPXCHG on the same word) that fails is before this
; exchange in the locked order, so the permit applied here covers it.
RemoteClear:
  xor eax, eax
  xchg [rdi + TCB_REMOTE_LINK], rax
  ret

; IpiPendingClearThenTake(rdi: pending, rsi: list): this CPU's wake IPI
; pending word := 0 (XCHG), then its remote list taken whole (XCHG with
; 0); returns the list. The clear comes before the take in this one
; routine, so a push after the take finds the pending word clear and sends
; a new wake IPI.
IpiPendingClearThenTake:
  xor eax, eax
  xchg [rdi], rax
  xor eax, eax
  xchg [rsi], rax
  ret

; The slot test (runtime_x64.cc, gSlotWindowBounds; runtime_x64.cc checks
; the constants with static_assert): rdi, t's ThreadId, loses its colour,
; then must lie in the window below the high-water mark and kTcbPrefix
; bytes into a slot (the window's base is a multiple of the stride, so
; its low 14 bits equal 0x100), and published: its state word nonzero (a
; slot below the mark is mapped; one a CPU's slot cache holds but has not
; published reads 0, runtime_x64.cc, AllocSlot). The mark is loaded with one MOV before any
; access to t, and ThreadUnparkTcb's reads of t come after it (reads are
; not reordered with other reads, Intel SDM Vol. 3A (253668-090US) §11.2.2);
; AllocSlot stores it last (SlotPublish). r11 is scratch: caller-saved under
; KRAKEN_SCC_ABI, and scc's trampoline has just used it for the routine
; table's address.
%macro SLOT_TEST 1
  mov r11, 0xFFFF8FFFFFFFFFFF
  and rdi, r11
  cmp rdi, [rel gSlotWindowBounds]
  jb %1
  cmp rdi, [rel gSlotWindowBounds + 8]
  jae %1
  mov r11d, edi
  and r11d, 0x3FFF
  cmp r11d, 0x100
  jne %1
  cmp qword [rdi + TCB_STATE], 0
  je %1
%endmacro

; SccKabiEntry4: slot 4's entry (scc_rt_unpark), for thread and handler
; context alike: no access to fs, no stack switch, nothing on any stack but
; the caller's return address (and, in thread context after a push onto
; the wake list, one word below it: ThreadUnparkTcb). t's colour is
; stripped, then ThreadUnparkTcb.
; The slot test (C1) is test-only (BACKLOG 18 h1, the no-hedge rule): the
; argument is a ThreadId, which certified code holds only as spawn, current
; or main's argument produced it, so it is a handed-out slot's TCB and the
; test never refuses. Without the mark load, ThreadUnparkTcb's first access
; to t (its home, [rdi + TCB_CPU_HOME]) is address-dependent on the id and
; so after the load of the id (loads are not reordered with other loads,
; Intel SDM Vol. 3A 11.2.2), and the id was stored after SpawnPublish's
; stores of t's words (stores are not reordered with other stores): no
; replacement load is needed.
; UNIT_CHECKS=1 (build.sh, a test build; UNPARK_SELFTEST and HEDGE_SELFTEST
; set it) keeps the test: a refusal goes to
; SccRtUnparkRefused(_, [rsp]), which ends the unit (or, under
; UNPARK_SELFTEST's probe, returns to the caller).
SccKabiEntry4:
%ifdef KRAKEN_UNIT_CHECKS
  SLOT_TEST .refused
  jmp ThreadUnparkTcb
.refused:
  mov rsi, [rsp]
  jmp SccRtUnparkRefused
%else
  mov r11, 0xFFFF8FFFFFFFFFFF
  and rdi, r11
  jmp ThreadUnparkTcb
%endif

; SccRtUnpark(rdi: t), the kernel's own call of slot 4's routine
; (runtime_x64.h): the same test and wake; a refusal goes to
; SccRtUnparkFault, which ends the unit with the unit's return address.
SccRtUnpark:
  SLOT_TEST .refused
  jmp ThreadUnparkTcb
.refused:
  jmp SccRtUnparkFault

; SlotPublish(rdi: t, rsi: header): AllocSlot's publication of a new
; slot's TCB t (runtime_x64.cc), its pages mapped and zeroed and below the
; high-water mark already (SlotChunkPublish): the object header at t - 8,
; self, saved := kSavedNone, rq := all zero, then, last, state :=
; kThreadAllocated, which lets the slot test take t (it refuses a slot
; whose state is 0). All plain MOVs in program order: writes are not
; reordered with other writes (Intel SDM Vol. 3A (253668-090US) §11.2.2),
; so a CPU that loads the mark, then t's nonzero state, and then reads t
; (the slot test, then ThreadUnparkTcb) sees every word above, and the zero
; fill before them (PageTakeCommit's string store, SDM §11.2.4.1).
SlotPublish:
  mov [rdi + TCB_HEADER_OFF], rsi
  mov [rdi + TCB_SELF], rdi
  mov dword [rdi + TCB_SAVED], SAVED_NONE
  xor eax, eax
%assign i 0
%rep RQ_QWORDS
  mov [rdi + TCB_RQ + 8 * i], rax
%assign i i + 1
%endrep
  mov qword [rdi + TCB_STATE], THREAD_ALLOCATED
  ret

; SlotChunkPublish(rdi: mark): AllocSlot's refill, under the slot lock,
; after every page of the slots below rdi is mapped (and came zeroed): the
; high-water mark (gSlotWindowBounds[1]) := rdi, one plain MOV, the only
; writer of the mark. A slot below it is mapped; it is a TCB only once
; SlotPublish has stored its state.
SlotChunkPublish:
  mov [rel gSlotWindowBounds + 8], rdi
  ret

; ThreadUnparkTcb(rdi: t), t a TCB (colour-free, checked): one permit for t,
; and t made runnable if it is parked. It serves slot 4's entry in thread
; and handler context alike (and SccRtUnpark). The whole body runs with
; IF = 0: the unparker stays on the CPU whose index it compares. Only t's
; home writes t's permit, state and wake-list membership.
; - t homed here: plain stores. permit := 1; if it was 0, t is blocked and
;   not on the local list: kWakeListed set, t pushed on this CPU's local
;   list, the push counted, the reschedule flag set; then IF as it was and
;   ThreadWakeKick (stub_x64.cc). No locked instruction.
; - t homed elsewhere: claim t's request word (LOCK CMPXCHG 0 -> 1). If the
;   claim fails, a request for t is on its way, and its home applies it
;   after this instruction (the home's exchange that clears the word,
;   RemoteClear, comes after it in the locked order), so this unpark
;   returns. If it wins: t's home read again (claim first, home second),
;   and ThreadUnparkRemote (thread_x64.cc) called with IF still 0 and
;   whether this is handler context (rsp on the interrupt stack, as
;   ThreadWakeKick tests): it pushes t on that CPU's remote list and sends
;   the wake IPI. Then IF as it was.
; Changes the caller-saved registers.
ThreadUnparkTcb:
  pushfq
  pop rdx
  cli
  mov ecx, [rdi + TCB_CPU_HOME]
  cmp ecx, [gs:CPU_INDEX]
  jne .remote
  mov rax, [rdi + TCB_PERMIT]
  mov qword [rdi + TCB_PERMIT], 1
  test rax, rax
  jnz .out
  cmp qword [rdi + TCB_STATE], THREAD_BLOCKED
  jne .out
  test qword [rdi + TCB_BOUND_FLAGS], WAKE_LISTED
  jnz .out
  or qword [rdi + TCB_BOUND_FLAGS], WAKE_LISTED
  mov rax, [gs:CPU_WAKE_HEAD]
  mov [rdi + TCB_WAKE_NEXT], rax
  mov [gs:CPU_WAKE_HEAD], rdi
  inc qword [gs:CPU_WAKE_PUSHES]
  mov qword [gs:CPU_RESCHED], 1
  test edx, 0x200
  jz .kick
  sti
.kick:
  jmp ThreadWakeKick
.remote:
  xor eax, eax
  mov esi, 1
  lock cmpxchg [rdi + TCB_REMOTE_LINK], rsi
  jne .out
  mov esi, [rdi + TCB_CPU_HOME]
  xor ecx, ecx
  mov rax, [gs:CPU_ISR_TOP]
  cmp rsp, rax
  jae .ctx
  sub rax, [rel gIsrStackBytes]
  cmp rsp, rax
  setae cl
.ctx:
  push rdx
  mov edx, ecx
  call ThreadUnparkRemote
  pop rdx
.out:
  test edx, 0x200
  jz .done
  sti
.done:
  ret

; The unit-end stop's loads, each folded into a routine its caller already
; called (smp_x64.cc; the routine it replaces in brackets), so that the
; stop costs no call on these paths.
        global IpiPendingClearThenLoad
        global SmpWaitLoad
        global OwnerAcquireCounted32Load
        global StopTrapRecordAndAck
        global StopTrapRecordLoad

; IpiPendingClearThenLoad(rdi: pending, rsi: word, rdx: kick): *pending := 0
; (XCHG, locked), then the qword at word into rax and the qword at kick into
; rdx (MOV each; the pair is returned in rax:rdx) [Xchg64]. The loads come
; after the locked exchange (SDM §11.2.2), so they see every locked write
; before the sender's pending exchange that let this vector in: a killer's
; Xchg64 of the kick word comes before its SendIpi's pending exchange.
IpiPendingClearThenLoad:
  xor eax, eax
  xchg [rdi], rax
  mov rax, [rsi]
  mov rdx, [rdx]
  ret

; SmpWaitLoad(rdi: word, rsi: want, rdx: acked): 0 if the qword at word
; is >= want (unsigned); else 1 if the qword at acked is nonzero, 2 if it
; is zero [OrdLoad64(word)]. Two plain loads, word first; loads are not
; reordered with other loads (SDM §11.2.2).
SmpWaitLoad:
  xor eax, eax
  cmp [rdi], rsi
  jae .out
  mov eax, 2
  cmp qword [rdx], 0
  je .out
  mov eax, 1
.out:
  ret

; OwnerAcquireCounted32Load(rdi: l, rsi: word): OwnerAcquireCounted32(l),
; then the qword at word (MOV), returned in place of the tag. The load
; comes after the locked compare-exchange that took the lock.
OwnerAcquireCounted32Load:
  inc qword [gs:CPU_LOCK_DEPTH]
  mov edx, [gs:CPU_INDEX]
  inc edx
.try:
  xor eax, eax
  lock cmpxchg [rdi], edx
  jz .held
.wait:
  pause
  cmp dword [rdi], 0
  jne .wait
  jmp .try
.held:
  mov rax, [rsi]
  ret

; StopTrapRecordAndAck(rdi: ack, rsi: rec, rdx: vector, rcx: error,
; r8: rip, r9: cr2, [rsp + 8]: rsp): a trap's loser (TrapStopClaim). ack is
; its Cpu::stop_acked, rec its six-word record (smp_x64.cc, gTrapRec). The
; five words, then rec[0] := 1, then *ack := 8 (kStopAckTrap): plain stores,
; kept in program order (stores are not reordered with other stores,
; SDM §11.2.2), so a CPU that reads the ack and then the record (one routine,
; StopTrapRecordLoad) reads this record.
StopTrapRecordAndAck:
  mov [rsi + 8], rdx
  mov [rsi + 16], rcx
  mov [rsi + 24], r8
  mov [rsi + 32], r9
  mov rax, [rsp + 8]
  mov [rsi + 40], rax
  mov qword [rsi], 1
  mov qword [rdi], 8
  ret

; StopTrapRecordLoad(rdi: ack, rsi: rec, rdx: out): the ending CPU, after
; its round. 0 unless *ack is 8 and rec[0] is 1; then rec[1..5] copied to
; out[0..4], and 1. The ack is loaded first; loads are not reordered with
; other loads (SDM §11.2.2).
StopTrapRecordLoad:
  xor eax, eax
  cmp qword [rdi], 8
  jne .no
  cmp qword [rsi], 1
  jne .no
  mov rcx, [rsi + 8]
  mov [rdx], rcx
  mov rcx, [rsi + 16]
  mov [rdx + 8], rcx
  mov rcx, [rsi + 24]
  mov [rdx + 16], rcx
  mov rcx, [rsi + 32]
  mov [rdx + 24], rcx
  mov rcx, [rsi + 40]
  mov [rdx + 32], rcx
  mov eax, 1
.no:
  ret

; A call's words (smp_x64.cc, CpuCall and ServeCalls; struct SmpCall,
; smp_ord_x64.h): only these routines touch them, so every request word is
; stored before the push's locked compare-exchange and loaded after the
; take's exchange, and every answer word is stored before done and loaded
; after it.
        global CallPublish
        global CallTakeFifo
        global CallAnswerNext
        global CallWaitLoad

; CallPublish(rdi: mailbox, rsi: req, rdx: fn, rcx: a0, r8: a1, r9: a2):
; req's fn, a0..a2 and done := 0, then req pushed: its next := head (a plain
; store), then LOCK CMPXCHG of the head from head to req, again until it
; holds (a failed one leaves the head in rax). The stores come before the
; locked instruction (SDM §11.2.2), which the target's exchange (CallTakeFifo)
; follows in the locked order (SDM §11.2.2).
CallPublish:
  mov [rsi + CALL_FN], rdx
  mov [rsi + CALL_A0], rcx
  mov [rsi + CALL_A0 + 8], r8
  mov [rsi + CALL_A0 + 16], r9
  mov qword [rsi + CALL_DONE], 0
  mov rax, [rdi]
.again:
  mov [rsi + CALL_NEXT], rax
  lock cmpxchg [rdi], rsi
  jne .again
  ret

; CallTakeFifo(rdi: mailbox, rsi: in, rdx: fn): the mailbox taken whole
; (XCHG with 0), the list reversed into arrival order (each next loaded,
; then stored: after the take only this CPU touches them), and its first
; call returned and loaded (CallLoad); 0 if none. Every load comes after
; the exchange (SDM §11.2.2).
CallTakeFifo:
  xor eax, eax
  xchg [rdi], rax
  xor ecx, ecx
.rev:
  test rax, rax
  jz .reversed
  mov r8, [rax + CALL_NEXT]
  mov [rax + CALL_NEXT], rcx
  mov rcx, rax
  mov rax, r8
  jmp .rev
.reversed:
  mov rax, rcx
  test rax, rax
  jnz CallLoad
  ret

; CallAnswerNext(rdi: e, rsi: in, rdx: fn, rcx: out): e's next loaded
; first (after done e's caller may return and its frame be gone), then e's
; r0..r2 := out[0..2], then e's done := 1: plain stores in order (SDM §11.2.2),
; so a caller that reads done and then the results (CallWaitLoad) reads
; these. The next call returned and loaded (CallLoad); 0 if none.
CallAnswerNext:
  mov rax, [rdi + CALL_NEXT]
  mov r8, [rcx]
  mov [rdi + CALL_R0], r8
  mov r8, [rcx + 8]
  mov [rdi + CALL_R0 + 8], r8
  mov r8, [rcx + 16]
  mov [rdi + CALL_R0 + 16], r8
%ifdef KRAKEN_SMP_NO_ANSWER
  ; SMP_NEG=no_answer: done is never set, so the caller's wait expires.
%else
  mov qword [rdi + CALL_DONE], 1
%endif
  test rax, rax
  jnz CallLoad
  ret

; CallLoad (rax: a call taken, rsi: in, rdx: fn; the two routines above
; jump here): *fn := its fn, in[0..2] := its a0..a2; rax kept.
CallLoad:
  mov r8, [rax + CALL_FN]
  mov [rdx], r8
  mov r8, [rax + CALL_A0]
  mov [rsi], r8
  mov r8, [rax + CALL_A0 + 8]
  mov [rsi + 8], r8
  mov r8, [rax + CALL_A0 + 16]
  mov [rsi + 16], r8
  ret

; CallWaitLoad(rdi: done, rsi: acked, rdx: out): 0 if the qword at done is
; nonzero, with the call's r0..r2 (after done in SmpCall) then copied to
; out[0..2]; else 1 if the qword at acked is nonzero, 2 if it is zero
; [SmpWaitLoad]. done is loaded first; loads are not reordered with other
; loads (SDM §11.2.2).
CallWaitLoad:
  cmp qword [rdi], 0
  je .unanswered
  mov rax, [rdi + CALL_R0 - CALL_DONE]
  mov [rdx], rax
  mov rax, [rdi + CALL_R0 - CALL_DONE + 8]
  mov [rdx + 8], rax
  mov rax, [rdi + CALL_R0 - CALL_DONE + 16]
  mov [rdx + 16], rax
  xor eax, eax
  ret
.unanswered:
  mov eax, 2
  cmp qword [rsi], 0
  je .out
  mov eax, 1
.out:
  ret

%ifdef KRAKEN_SMP_ROUNDS
; The round's publication (smp_x64.cc, RoundBounded and ServeRound): images
; that run a round only (SMP_SELFTEST or UNIT_STOP_TEST, build.sh), so a
; production object is as without them.
        global RoundPublish
        global RoundTake

; RoundPublish(rdi: gen, rsi: call, rdx: fn, rcx: arg): call[0] := fn,
; call[1] := arg, then *gen := *gen + 1, which is returned. The caller holds
; the round's lock, so it is the one writer of the three words. Plain MOV
; stores, kept in program order (stores are not reordered with other
; stores, SDM §11.2.2): a CPU that reads the new generation and then the pair
; (RoundTake) reads this pair.
RoundPublish:
  mov [rsi], rdx
  mov [rsi + 8], rcx
  mov rax, [rdi]
  inc rax
  mov [rdi], rax
  ret

; RoundTake(rdi: gen, rsi: call, rdx: seen, rcx: out): the qword at gen;
; 0 if the qword at seen (this CPU's round_seen) is >= it (unsigned); else
; call[0..1] copied to out[0..1] and the generation returned. The generation
; is loaded first; loads are not reordered with other loads (SDM §11.2.2).
RoundTake:
  mov rax, [rdi]
  cmp [rdx], rax
  jae .none
  mov r8, [rsi]
  mov [rcx], r8
  mov r8, [rsi + 8]
  mov [rcx + 8], r8
  ret
.none:
  xor eax, eax
  ret
%endif

; Xchg32(rdi: p, esi: v): the old *p; *p := v (XCHG, locked). The idle
; claim, the idle store's counterpart: a spawner takes CPU c only if this
; returned 1 on c's idle word.
Xchg32:
  mov eax, esi
  xchg [rdi], eax
  ret

; HandPushRemote(rdi: list, rsi: t): pushes t, already runnable and with its
; home already stored (the list's CPU), onto the hand-over list at list:
; t's hand-over link := head (a plain store), then LOCK CMPXCHG of the list
; head from head to t, again until it holds. The link's store, and every
; earlier store of this CPU to t, come before the locked push; the list's
; owner takes the whole list with an exchange (IpiPendingClearThenTake2)
; and only then reads t's words.
; The link is t's wake_next word: a thread on a hand-over list is never on
; a local wake list (its kWakeListed bit is clear: a new thread was never
; on one), and only the list's owner touches the word after its take. The
; request word (remote_link) is not touched, so a claim made on t in
; transit is kept.
HandPushRemote:
  mov rax, [rdi]
.again:
  mov [rsi + TCB_HAND_NEXT], rax
  lock cmpxchg [rdi], rsi
  jne .again
  ret

; SpawnPublish(rdi: t, rsi: in, edx: home, rcx: list or 0): a spawned
; child's publication (thread_x64.cc, SccRtSpawn; in, a SpawnInit on the
; spawner's stack, smp_ord_x64.h). In program order: the live count's
; locked add (if in->live); gpr := 0, then the argument registers and rsp;
; the stack word at rsp := 0; rip, bad_mask, MXCSR and kernel_code;
; saved := kSavedFull; state := kThreadRunnable; cpu_home :=
; home; then, with a list, the push (HandPushRemote's loop). Plain stores
; are not reordered with other stores nor with the locked push
; (Intel SDM Vol. 3A (253668-090US) §11.2.2), so a CPU that sees t's home
; (ThreadUnparkTcb reads it first) or takes t off the list sees every word
; before it.
; Changes rax, r8 and the argument registers.
SpawnPublish:
  mov r8, [rsi + SI_LIVE]
  test r8, r8
  jz .counted
  mov eax, 1
  lock xadd [r8], rax
.counted:
  xor eax, eax
%assign i 0
%rep 16
  mov [rdi + TCB_GPR + 8 * i], rax
%assign i i + 1
%endrep
  mov r8, [rsi + SI_RDI]
  mov [rdi + TCB_GPR_RDI], r8
  mov r8, [rsi + SI_RSI]
  mov [rdi + TCB_GPR_RSI], r8
  mov r8, [rsi + SI_RDX]
  mov [rdi + TCB_GPR_RDX], r8
  mov r8, [rsi + SI_RCX]
  mov [rdi + TCB_GPR_RCX], r8
  mov r8, [rsi + SI_R8]
  mov [rdi + TCB_GPR_R8], r8
  mov r8, [rsi + SI_R9]
  mov [rdi + TCB_GPR_R9], r8
  mov r8, [rsi + SI_RSP]
  mov [rdi + TCB_GPR_RSP], r8
  mov qword [r8], 0
  mov r8, [rsi + SI_RIP]
  mov [rdi + TCB_RIP], r8
  mov r8, [rsi + SI_BAD_MASK]
  mov [rdi + TCB_BAD_MASK], r8
  stmxcsr [rdi + TCB_MXCSR]
  mov r8, [rsi + SI_KERNEL_CODE]
  mov [rdi + TCB_KERNEL_CODE], r8w
  mov dword [rdi + TCB_SAVED], SAVED_FULL
  mov qword [rdi + TCB_STATE], THREAD_RUNNABLE
  mov [rdi + TCB_CPU_HOME], edx
  test rcx, rcx
  jz .done
  mov rax, [rcx]
.again:
  mov [rdi + TCB_HAND_NEXT], rax
  lock cmpxchg [rcx], rdi
  jne .again
.done:
  ret

; IpiPendingClearThenTake2(rdi: pending, rsi: wake list, rdx: hand list,
; rcx: where the hand list goes): this CPU's wake IPI pending word := 0
; (XCHG), then the hand-over list taken whole (XCHG with 0) and stored at
; rcx, then the remote wake list taken whole (XCHG with 0), which is
; returned. The clear comes before both takes in this one routine, so a
; push onto either list after its take finds the pending word clear and
; sends a new wake IPI.
IpiPendingClearThenTake2:
%if KRAKEN_SPAWN_NEG == 5
  ; SPAWN_NEG=take_order: the clear after the takes (a push between a take and
  ; the clear finds the pending word set and sends no IPI).
  xor eax, eax
  xchg [rdx], rax
  mov [rcx], rax
  xor eax, eax
  xchg [rsi], rax
  ; The window between the takes and the clear, widened (256 PAUSEs) so
  ; that the self-test's pushes land in it.
  mov r8d, 256
.neg_wait:
  pause
  dec r8d
  jnz .neg_wait
  xor r8d, r8d
  xchg [rdi], r8
  ret
%else
  xor eax, eax
  xchg [rdi], rax
  xor eax, eax
  xchg [rdx], rax
  mov [rcx], rax
  xor eax, eax
  xchg [rsi], rax
  ret
%endif

; RemoteWork2(rdi: a, rsi: b): *a | *b (two plain MOV loads, value only):
; nonzero when either of this CPU's remote lists (the wake requests, the
; hand-overs) holds a thread. A stale zero is harmless: a push after the
; load finds the IPI's pending word clear (the owner clears it before its
; takes) and sends a wake IPI.
RemoteWork2:
  mov rax, [rdi]
  or rax, [rsi]
  ret
