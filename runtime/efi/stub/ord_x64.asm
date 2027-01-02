; Kraken EFI stub, x86-64: the spin locks' instructions (ord_x64.h). Every
; lock of the stub takes and gives its word through these routines; no C++
; atomic or inline asm is left in a lock body. Assembled for every x64
; image (build.sh). System V (KRAKEN_SCC_ABI): arguments in rdi, rsi; the
; result in rax; only rax, rdx and the argument registers are changed, all
; caller-saved.
;
; Intel SDM Vol. 3A (253668-090US):
; - An aligned doubleword or quadword access is atomic (SDM §11.1.1).
;   Every lock word is a naturally aligned uint32_t or uint64_t.
; - XCHG with a memory operand is locked, with or without the LOCK prefix
;   (SDM §11.1.2.1, SDM §11.1.2.2); locked instructions have one total order
;   (SDM §11.2.2). So of the CPUs that exchange 1 into a free word,
;   exactly one reads 0: that one holds the lock.
; - Reads or writes cannot be reordered with locked instructions (SDM §11.2.2,
;   locked): no access of the critical section is performed before the
;   XCHG that took the lock.
; - Writes are not reordered with older reads (SDM §11.2.2) nor with other
;   writes (SDM §11.2.2): the plain MOV that frees the word is seen by every CPU
;   after every access of the critical section.
; - PAUSE is the spin-wait hint (SDM §11.10.2); the waiting loop's CMP is a plain
;   read that orders nothing: the lock is taken only by the XCHG after it.
; - CLI clears IF, STI sets it (SDM §7.8.1); IF = 0 inhibits maskable
;   interrupts on this CPU.

        bits    64
        default rel
TCB_STATE_ORD   equ 304    ; SccTcb::state, IsSlotTcb's state test (smp_ord_x64.h checks 304 as TCB_STATE)
        section .text
        global SpinAcquire32
        global SpinRelease32
        global SpinAcquire64
        global SpinRelease64
        global SpinTry64
        global CasTry32
        global CasTry64
        global OrdLoad32
%ifdef KRAKEN_LOAD16
        global Load16
%endif
%ifdef KRAKEN_LINE_STOP_TEST
        global LineStopWaitLoad16
%endif
        global LendFind
        global LendFindCells
        global LendPublish
        global LendPublishZero
        global LendZeroAcquire
        global LendDropZeroAcquire
        global LendStateSwap
        global OrdLoad64
        global Cas128
        global IsSlotTcb
        global PteStore
        global ZeroPages
        global PteFillLink
        global OrdFetchOr64
        global OrdFetchOr32
        global OrdFetchAnd64
        global IrqSaveCli
        global IrqRestore
        global SpinAcquireIrq32
        global SpinReleaseIrq32
        global SpinTryIrq64
        global IrqDisable
        global IrqEnable
        global IdleStiHltCli
        global IrqWindow
        global TlbRetire
        global TlbGateNow
        global TlbGateSelf
        global WpOffIrq
        global WpRestoreIrq
        global PteStoreWpRestoreIrq
        global InvlpgAt
        global WriteCr0
        global WriteCr3
        global WriteCr4
        global ApicMmioRead
        global ApicMmioWrite
        global ApicMsrRead
        global ApicMsrWrite
        global X2apicIpiSend
        global MmioWrite32Mfence
        global TscDeadlineWrite
        global SccRtExitThreadEntry
        global ThreadWakeKick
        global ThreadTimerArm
        global ThreadTimerDisarm
        extern gIsrStackBytes
        extern gLendPoolLo
        extern gLendPoolBytes
        extern gLendHeads
        extern gLendCycle
        extern SpinAcquireCounted32
        extern gSlotWindowBounds
        extern gTimerMode
        extern gX2apic
        extern gTicksPerSecond
        extern gTickCount
        extern ExitThreadIrqOff
%ifdef KRAKEN_DOMAINS
        global DomParkKilled
        extern DomParkKilledIrqOff
%endif
        global CfgWrite16Readback
        global CfgRead8
        global CfgRead16
        global CfgRead32
        global CfgWrite32Readback
        global CfgWrite16Verify
        global CfgWrite32Verify
        global MmioRead32
        global MmioWrite32
        global MmioRead8
        global MmioRead16
        global MmioWrite8
        global MmioWrite16
        global MmioSelectRead32
        global MmioRead32Drain
        global MmioRead8Drain
        global MsixEntryProgram
        global IoApicRead
        global IoApicWrite
        global OnceTry32
        global OrdStore32
        global Xchg8
        global Load8
        global OrdMfence
        global WcFence
        global Wbinvd
        global Xadd32

; SpinAcquire32(rdi: l): returns once this CPU changed the dword at l from
; 0 to 1 (XCHG).
SpinAcquire32:
  mov eax, 1
  xchg [rdi], eax
  test eax, eax
  jz .held
.wait:
  pause
  cmp dword [rdi], 0
  jne .wait
  jmp SpinAcquire32
.held:
  ret

; SpinRelease32(rdi: l): the dword at l := 0 (one MOV store).
SpinRelease32:
  mov dword [rdi], 0
  ret

; SpinAcquire64(rdi: l): SpinAcquire32 for a quadword lock word.
SpinAcquire64:
  mov eax, 1
  xchg [rdi], rax
  test rax, rax
  jz .held
.wait:
  pause
  cmp qword [rdi], 0
  jne .wait
  jmp SpinAcquire64
.held:
  ret

; SpinRelease64(rdi: l): the quadword at l := 0 (one MOV store).
SpinRelease64:
  mov qword [rdi], 0
  ret

; SpinTry64(rdi: l) -> 1 if this CPU changed the quadword at l from 0 to 1
; (XCHG), else 0. For a word that is only 0 or 1: a failed try writes 1
; over 1.
SpinTry64:
  mov eax, 1
  xchg [rdi], rax
  xor eax, 1
  ret

; CasTry32(rdi: l, esi: token) -> the dword at l before (LOCK CMPXCHG
; 0 -> token): 0 if this CPU took the lock. A failed compare still writes
; the old value back, locked (Vol. 2A CMPXCHG: "never produces a locked
; read without also producing a locked write").
CasTry32:
  xor eax, eax
  lock cmpxchg [rdi], esi
  ret

; CasTry64(rdi: l, rsi: token) -> the quadword at l before (LOCK CMPXCHG
; 0 -> token): 0 if this CPU took the lock.
CasTry64:
  xor eax, eax
  lock cmpxchg [rdi], rsi
  ret

; OrdLoad32(rdi: p) -> the dword at p (one MOV load).
OrdLoad32:
  mov eax, [rdi]
  ret

; OrdLoad64(rdi: p) -> the quadword at p (one MOV load).
OrdLoad64:
  mov rax, [rdi]
  ret

; Cas128(rdi: p, rsi: lo, rdx: hi, rcx: nlo, r8: nhi) -> the old 16 bytes at
; p as {lo, hi} in rax:rdx; they become (nlo, nhi) if they were (lo, hi).
; One LOCK CMPXCHG16B (SDM Vol. 2A, CMPXCHG8B/CMPXCHG16B: rdx:rax compared
; with m128, rcx:rbx stored if equal, else m128 loaded into rdx:rax; a #GP
; if p is not 16-aligned); locked, so in the one total order of locked
; instructions (SDM §11.2.2). The caller tests old == (lo, hi). rbx is
; callee-saved: pushed and restored here. The only 16-byte CAS outside the
; trusted files (entry.asm, heal_ord_x64.asm).
Cas128:
  push rbx
  mov rax, rsi
  mov rbx, rcx
  mov rcx, r8
  lock cmpxchg16b [rdi]
  pop rbx
  ret

; PteStore(rdi: entry, rsi: value): *entry := value (x64_mmu.cc): the whole
; paging-structure entry in one aligned MOV, after every earlier store of
; this CPU (the table page's zero fill among them), so a walk that reads
; the entry sees either nothing or the final entry.
PteStore:
  mov [rdi], rsi
  ret

; ZeroPages(rdi: base, rsi: pages): base[0, pages * 4096) := 0, one plain
; qword MOV at a time: a new page-table page's zero fill made by NASM
; stores, which come before the entry that points to it (PteStore or
; PteStoreWpRestoreIrq, later in program order; writes are not reordered
; with other writes, Intel SDM Vol. 3A (253668-090US) §11.2.2).
; DmarZeroFlushPage (entry.asm) fills its pages the same way.
ZeroPages:
  shl rsi, 9
  jz .done
  xor eax, eax
.next:
  mov [rdi], rax
  add rdi, 8
  dec rsi
  jnz .next
.done:
  ret

; PteFillLink(rdi: table, rsi: first, rdx: step, rcx: entry, r8: link): a
; large page's replacement table filled and linked in one routine
; (x64_mmu.cc, SplitLargePage): table[i] := first + i * step for i = 0..511,
; one aligned qword MOV each, then *entry := link, one aligned MOV, last.
; The 512 stores come before the link store in program order, and writes
; are not reordered with other writes
; (Intel SDM Vol. 3A (253668-090US) §11.2.2), so a page walk that reads the
; new link finds every entry of the table already written; one that reads
; the old entry still sees the large page, which maps the same translations.
PteFillLink:
  mov r9d, 512
.next:
  mov [rdi], rsi
  add rdi, 8
  add rsi, rdx
  dec r9d
  jnz .next
  mov [rcx], r8
  ret

; IsSlotTcb(rdi: a, a ThreadId without its colour): 1 if a is the TCB of a
; slot AllocSlot has handed out, kTcbPrefix (0x100) bytes into a slot below
; the high-water mark, else 0 (runtime_x64.cc, gSlotWindowBounds; the
; constants are checked there), and published: its state word (TCB_STATE_ORD)
; nonzero (SlotPublish stores it last; a slot below the mark that a CPU's
; slot cache holds reads 0). The mark is one MOV, so a caller's later
; reads of the TCB come after it (reads are not reordered with other reads,
; Intel SDM Vol. 3A (253668-090US) §11.2.2); a refill stores it once the
; chunk's pages are mapped (SlotChunkPublish). [0] is never written.
IsSlotTcb:
  xor eax, eax
  cmp rdi, [rel gSlotWindowBounds]
  jb .no
  cmp rdi, [rel gSlotWindowBounds + 8]
  jae .no
  mov ecx, edi
  and ecx, 0x3FFF
  cmp ecx, 0x100
  jne .no
  cmp qword [rdi + TCB_STATE_ORD], 0
%ifndef KRAKEN_SLOT_NEG_NO_STATE
  setne al
%else
  mov eax, 1  ; SLOT_NEG=no_state_test (build.sh, a test build): the state test skipped
%endif
.no:
  ret

; OrdFetchOr64(rdi: p, rsi: bits) -> the quadword at p before; it becomes
; old | bits by LOCK CMPXCHG, again from the value read until it succeeds
; (a failed CMPXCHG loads the current value into rax). A locked
; instruction: no read or write is reordered with it (SDM §11.2.2).
OrdFetchOr64:
  mov rax, [rdi]
.again:
  mov rcx, rax
  or rcx, rsi
  lock cmpxchg [rdi], rcx
  jnz .again
  ret

; OrdFetchOr32(rdi: p, esi: bits) -> the doubleword at p before; it becomes
; old | bits, the same way on the naturally aligned doubleword alone (no
; byte outside it is read or written).
OrdFetchOr32:
  mov eax, [rdi]
.again:
  mov ecx, eax
  or ecx, esi
  lock cmpxchg [rdi], ecx
  jnz .again
  ret

; OrdFetchAnd64(rdi: p, rsi: mask) -> the quadword at p before; it becomes
; old & mask, the same way.
OrdFetchAnd64:
  mov rax, [rdi]
.again:
  mov rcx, rax
  and rcx, rsi
  lock cmpxchg [rdi], rcx
  jnz .again
  ret

; IrqSaveCli() -> RFLAGS before; IF := 0.
IrqSaveCli:
  pushfq
  pop rax
  cli
  ret

; IrqRestore(rdi: rflags): IF := rflags.IF (bit 9; STI only if it was set).
IrqRestore:
  test edi, 0x200
  jz .done
  sti
.done:
  ret

; SpinAcquireIrq32(rdi: l) -> RFLAGS before: IF := 0, then SpinAcquire32's
; loop, in one routine.
SpinAcquireIrq32:
  pushfq
  pop rdx
  cli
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
  mov rax, rdx
  ret

; SpinReleaseIrq32(rdi: l, rsi: rflags): the dword at l := 0 (MOV), then
; IF := rflags.IF.
SpinReleaseIrq32:
  mov dword [rdi], 0
  test esi, 0x200
  jz .done
  sti
.done:
  ret

; SpinTryIrq64(rdi: l, rsi: *rflags) -> SpinTry64(l), after *rflags :=
; RFLAGS and IF := 0, in one routine: the try runs with interrupts masked.
SpinTryIrq64:
  pushfq
  pop rdx
  cli
  mov [rsi], rdx
  mov eax, 1
  xchg [rdi], rax
  xor eax, 1
  ret

; ---------------------------------------------------------------------------
; The interrupt flag, the control registers, the TLB and the local APIC's
; ordered writes (ord_cpu_x64.h). Intel SDM, combined volumes:
; - CLI clears IF, STI sets it. "If IF = 0, maskable hardware interrupts
;   remain inhibited on the instruction boundary following an execution of
;   STI ... No interrupts can be recognized if an execution of CLI
;   immediately follow such an execution of STI ... The inhibition ends
;   after ... the execution of the next instruction" (SDM Vol. 2B, STI).
; - INVLPG and MOV to a control register are serializing instructions
;   (SDM Vol. 3A §11.3), and reads or writes cannot be reordered with
;   serializing instructions (SDM §11.2.2): every store before the call
;   (a page-table entry, say) is performed before the invalidation or the
;   control-register write.
; - Writes cannot pass an earlier MFENCE or LFENCE; reads cannot pass an
;   earlier LFENCE or MFENCE (SDM §11.2.2).

; IrqDisable(): IF := 0.
IrqDisable:
  cli
  ret

; IrqEnable(): IF := 1. An interrupt pending now is recognized after the
; next instruction (the RET), so on return the caller's code runs with
; interrupts deliverable.
IrqEnable:
  sti
  ret

; Rule L. gTlbGen (smp_x64.cc,
; a line of its own, starting at 1) is the retire generation; only TlbRetire
; changes it. Cpu::tlb_seen (TLB_SEEN; x64.h, checked by the TLB_SELFTEST
; row; entry.asm and runtime.asm carry the same equ) holds in bits 0-62 the
; generation this CPU last flushed for, and bit 63 while it is in its idle
; wait; only this CPU writes it. The flush is MOV to CR3 with CR4.PCIDE = 0
; (CheckPagingMode refuses PCIDE): every TLB entry for PCID 000H except
; global pages, and every paging-structure cache entry (SDM §5.10.4.1); the
; runtime maps no global page. A CPU whose tlb_seen is at least a retire's
; tag, or which is idle, holds no translation the retire's clears removed
; (smp_x64.cc, TlbAllFlushedSince). No retire sends a shoot-down interrupt;
; the only interrupt rule L sends is a wake (smp_x64.cc, TlbLaggards) to the
; CPUs holding back a tag that a large-object allocation waits on.
        extern gTlbGen
%ifdef KRAKEN_TLB_KICK_TEST
        extern gTlbKickGates      ; stack_x64.cc (TLB_KICK_TEST=1): per CPU
%endif
%ifndef KRAKEN_TLB_NEG_OFF8
TLB_SEEN        equ 776
%else  ; TLB_NEG=off8 (build.sh): 8 off, still in idle's padding; the TLB_SELFTEST row must FAIL
TLB_SEEN        equ 784
%endif

; IdleStiHltCli(): the idle wait. STI's inhibition covers the HLT that
; follows it, so an interrupt pending at the STI is taken after the HLT
; has started and wakes it: no wake between the caller's last test and the
; HLT is lost. After the interrupt, IF := 0 again.
; Rule L: before the STI, tlb_seen's bit 63 := 1 (BTS, own word): this CPU
; runs nothing but STI and HLT until the exit below or an interrupt entry's
; (entry.asm, isr_standard_stub), so a retire need not wait for it. After
; the CLI, the idle exit: bit 63 := 0 with XCHG, which is locked, so the
; clear is globally visible before the generation load after it
; (SDM §11.2.3.9); then the gate: if gTlbGen differs from tlb_seen, CR3 is
; reloaded (serializing, SDM §11.3) and tlb_seen := the loaded generation.
; Changes rax and rcx.
IdleStiHltCli:
%ifdef KRAKEN_TLB_KICK_TEST  ; TLB_KICK_TEST=1 (build.sh): the idle exits count with TlbGateSelf's gates
  mov eax, [gs:36]
  lea rcx, [rel gTlbKickGates]
  inc qword [rcx + rax*8]
%endif
  bts qword [gs:TLB_SEEN], 63
  sti
  hlt
  cli
  mov rax, [gs:TLB_SEEN]
  btr rax, 63
  xchg [gs:TLB_SEEN], rax
  mov rax, [gTlbGen]
  cmp rax, [gs:TLB_SEEN]
  jne .flush
  ret
.flush:
  mov rcx, cr3
%ifndef KRAKEN_TLB_NEG_NO_FLUSH  ; TLB_NEG=no_flush (build.sh): the mark stored, no flush
  mov cr3, rcx
%endif
  mov [gs:TLB_SEEN], rax
  ret

; TlbRetire() -> rax: gTlbGen += 1 (LOCK XADD; locked instructions have one
; total order and no load or store passes one, SDM §11.2.3.8, SDM §11.2.3.9),
; the new value returned: the tag of the clears before the call. A caller
; calls it after its last leaf clear (each a PteStoreWpRestoreIrq MOV that
; returned before this call) and before it publishes the tag.
TlbRetire:
  mov eax, 1
  lock xadd [gTlbGen], rax
  inc rax
  ret

; TlbGateNow(): the gate, unconditionally: rax := gTlbGen; CR3 := CR3
; (SDM §5.10.4.1; serializing, SDM §11.3); tlb_seen := rax. A new AP calls
; it right after its locked join (smp_x64.cc, SmpApJoin), so its generation
; load follows the join. Changes rax and rcx.
TlbGateNow:
  mov rax, [gTlbGen]
  mov rcx, cr3
%ifndef KRAKEN_TLB_NEG_NO_FLUSH  ; TLB_NEG=no_flush (build.sh): the mark stored, no flush
  mov cr3, rcx
%endif
  mov [gs:TLB_SEEN], rax
  ret

; TlbGateSelf(): the gate on this CPU, as at a dispatch: if gTlbGen differs
; from tlb_seen, CR3 := CR3 and tlb_seen := the generation loaded before
; it. A taker calls it, IF = 0, before TlbAllFlushedSince (stack_x64.cc,
; TakeTrimmed), so its own CPU is never what holds a reuse back, and any
; old translation it held for the range is gone before the re-bind; and
; every interrupt's end calls it (thread_x64.cc, ThreadPreemptCheck). Bit 63
; is clear: the caller runs a thread, or is an interrupt's end, after the
; idle exit at its entry (entry.asm). Like every gate here it relies on the
; stack window's leaves never setting G (x64_mmu.cc, Map4kPage): MOV to CR3
; does not flush global entries while CR4.PGE is set. Changes rax and rcx.
TlbGateSelf:
%ifdef KRAKEN_TLB_KICK_TEST  ; TLB_KICK_TEST=1 (build.sh): this CPU's count of the gates outside a dispatch
  mov eax, [gs:36]
  lea rcx, [rel gTlbKickGates]
  inc qword [rcx + rax*8]
%endif
  mov rax, [gTlbGen]
  cmp rax, [gs:TLB_SEEN]
  jne .flush
  ret
.flush:
  mov rcx, cr3
%ifndef KRAKEN_TLB_NEG_NO_FLUSH  ; TLB_NEG=no_flush (build.sh): the mark stored, no flush
  mov cr3, rcx
%endif
  mov [gs:TLB_SEEN], rax
  ret

%ifdef KRAKEN_TLB_SELFTEST
; TLB_SELFTEST=1 (build.sh): the offset this file uses, for the row that
; compares it with offsetof(Cpu, tlb_seen) (stack_x64.cc, the tlb line).
        global gTlbSeenAsm
gTlbSeenAsm: dq TLB_SEEN
%endif
%ifdef KRAKEN_RSEQ_SELFTEST
; RSEQ_SELFTEST=1 (build.sh): ThreadTimerArm's guard offset, for the layout
; row (rseq_selftest_x64.cc).
        global gRseqFbActOrd
gRseqFbActOrd: dq RSEQ_FB_ACT
%endif

; IrqWindow(): interrupts let in for one instruction boundary. STI's
; inhibition covers the NOP; the boundary after the NOP admits a pending
; interrupt before the CLI. Without the NOP, CLI would directly follow STI
; and no interrupt could be recognized.
IrqWindow:
  sti
  nop
  cli
  ret

; SccRtExitThreadEntry(): slot 6, scc_rt_exit_thread. IF := 0 as the
; routine's first instruction, then the C++ body (ExitThreadIrqOff, which
; runs with interrupts masked and never returns). The exiting thread may
; have woken another just before the call; with the CLI first, no
; preemption is taken inside the routine before its stack goes back.
SccRtExitThreadEntry:
  cli
  jmp ExitThreadIrqOff

%ifdef KRAKEN_LOAD16
; Load16(rdi: a, rsi: lo, rdx: hi), the images with a 16-byte pair reader
; (build.sh): one MOVDQA of the 16 bytes at a (16-aligned; a #GP if not),
; then its low quadword to *lo and its high quadword to *hi. The one load
; is single-copy atomic on every CPU the stub runs on (W16; boot checks
; it). Also changes xmm0 (caller-saved; no kernel C code keeps a value in
; it, -mgeneral-regs-only).
Load16:
  movdqa xmm0, [rdi]
  movq [rsi], xmm0
  movhps [rdx], xmm0
  ret
%endif

%ifdef KRAKEN_LINE_STOP_TEST
; LineStopWaitLoad16(rdi: flag, rsi: ticks, rdx: pair, rcx: out) -> 1 if the
; doubleword at flag became nonzero within ticks counter ticks, with the 16
; bytes at pair (16-aligned) then loaded by one MOVDQA and stored to out
; (16 bytes); else 0, out untouched. LINE_STOP_TEST only: the stop test's
; check of the closure CPU 1 swapped before it set the flag. The flag load
; and the pair load are both here, in that order (loads are not reordered
; with other loads, SDM §11.2.2), so the pair is read no earlier than the flag
; that was seen set. Also changes r8, r9 and xmm0 (caller-saved).
LineStopWaitLoad16:
  mov r8, rdx
  rdtsc
  shl rdx, 32
  or rax, rdx
  mov r9, rax                ; t0
.poll:
  mov eax, [rdi]
  test eax, eax
  jnz .got
  pause
  rdtsc
  shl rdx, 32
  or rax, rdx
  sub rax, r9
  cmp rax, rsi
  jbe .poll
  xor eax, eax
  ret
.got:
  movdqa xmm0, [r8]
  movdqu [rcx], xmm0
  mov eax, 1
  ret
%endif

%ifdef KRAKEN_DOMAINS
; DomParkKilled(rdi: self), DOMAINS images: a victim parks as killed.
; IF := 0 as the routine's first instruction, then the C++ body
; (DomParkKilledIrqOff, with self still in rdi; it never returns). Its
; callers run with interrupts masked or not.
DomParkKilled:
  cli
  jmp DomParkKilledIrqOff
%endif

; WpOffIrq(rdi: *cr0) -> RFLAGS before: IF := 0, *cr0 := CR0, then CR0.WP
; (bit 16) := 0, in one routine, so no interrupt runs while WP is clear.
WpOffIrq:
  pushfq
  pop rax
  cli
  mov rdx, cr0
  mov [rdi], rdx
  btr rdx, 16
  mov cr0, rdx
  ret

; WpRestoreIrq(rdi: cr0, rsi: rflags): CR0 := cr0 (WP as it was), then IF
; := rflags.IF.
WpRestoreIrq:
  mov cr0, rdi
  test esi, 0x200
  jz .done
  sti
.done:
  ret

; PteStoreWpRestoreIrq(rdi: entry, rsi: value, rdx: cr0, rcx: rflags): a
; page-table leaf written whole, then WpRestoreIrq's work, in one routine
; (x64_mmu.h, DisableWriteProtection::StoreAndRestore): *entry := value in
; one aligned MOV, after every earlier store of this CPU (a new table
; page's zero fill and the entries that link it among them; writes are not
; reordered with other writes, Intel SDM Vol. 3A (253668-090US) §11.2.2),
; so a page walk reads either the old entry or the new one; then CR0 :=
; cr0 (WP as it was), then IF := rflags.IF. The store is made while WP is
; still clear. The leaf costs no call of its own: it replaces the
; WpRestoreIrq call that ends the write-protection scope.
PteStoreWpRestoreIrq:
  mov [rdi], rsi
  mov cr0, rdx
  test ecx, 0x200
  jz .done
  sti
.done:
  ret

; InvlpgAt(rdi: p): the TLB entries for the page holding p invalidated
; (INVLPG, serializing: the caller's page-table stores before it).
InvlpgAt:
  invlpg [rdi]
  ret

; WriteCr0/3/4(rdi: v): the control register := v (MOV to CR, serializing).
; CR3: the TLB entries that are not global are flushed; CR4.PGE toggled:
; every entry is.
WriteCr0:
  mov cr0, rdi
  ret
WriteCr3:
  mov cr3, rdi
  ret
WriteCr4:
  mov cr4, rdi
  ret

; The local APIC's registers (x64.h, ApicOps); reg (esi) is the xAPIC MMIO
; offset / 4. ApicMmioRead / ApicMmioWrite: one 32-bit MOV at lapic (rdi)
; + 4 * reg, the CPU's uncached mapping of its xAPIC page. ApicMsrRead /
; ApicMsrWrite: RDMSR / WRMSR of 800h + reg / 4 (x2APIC mode,
; SDM Vol. 3A §13.12.1.2), the high half (edx) 0 on a write and dropped on a read; rdi
; unused. A WRMSR to an x2APIC register is not serializing (SDM §13.12.3):
; these are the accesses with no ordering need of their own (EOI, timer,
; LVT, SVR, TPR, ESR, ISR, IRR). The ICR is X2apicIpiSend.
ApicMmioRead:
  mov esi, esi
  mov eax, [rdi + rsi*4]
  ret

ApicMmioWrite:
  mov esi, esi
  mov [rdi + rsi*4], edx
  ret

ApicMsrRead:
  mov ecx, esi
  shr ecx, 2
  add ecx, 0x800
  rdmsr
  ret

ApicMsrWrite:
  mov ecx, esi
  shr ecx, 2
  add ecx, 0x800
  mov eax, edx
  xor edx, edx
  wrmsr
  ret

; X2apicIpiSend(rdi: unused, esi: dest, edx: low): the x2APIC ICR (MSR
; 830h, destination in bits 63:32, SDM Vol. 3A §13.12.9) := dest:low, one
; WRMSR after MFENCE; LFENCE: "A WRMSR to an APIC register may complete
; before all preceding stores are globally visible; software can prevent
; this by inserting ... the sequence MFENCE;LFENCE before the WRMSR"
; (SDM §13.12.3). No busy wait: the x2APIC ICR has no delivery
; status bit (SDM §13.12.9). One WRMSR is one access: IF need not be masked.
X2apicIpiSend:
  mfence
  lfence
  mov ecx, 0x830
  mov eax, edx
  mov edx, esi
  wrmsr
  ret

; MmioWrite32Mfence(rdi: p, esi: v): *p := v (one 32-bit MOV), then
; MFENCE. "In xAPIC mode ... software must order the memory-mapped write
; to the LVT entry that enables TSC-deadline mode and any subsequent WRMSR
; to the IA32_TSC_DEADLINE MSR ... by executing the MFENCE instruction
; after the memory-mapped write and before any WRMSR" (SDM §13.5.4.1,
; Vol. 3A).
MmioWrite32Mfence:
  mov [rdi], esi
  mfence
  ret

; TscDeadlineWrite(rdi: v): IA32_TSC_DEADLINE (MSR 6E0h, architectural) :=
; v (WRMSR, edx:eax).
TscDeadlineWrite:
  mov ecx, 0x6E0
  mov eax, edi
  mov rdx, rdi
  shr rdx, 32
  wrmsr
  ret

; ThreadWakeKick, jumped to by ThreadUnparkTcb (runtime_x64.cc) after it
; pushed a wake. In handler context (rsp inside IST 1: [gs:16] - the IST
; size <= rsp < [gs:16]) it returns: the interrupt's end looks at the wake
; list. In thread context, when a timer mode is set (gTimerMode 1: TSC
; deadline, 2: LAPIC one-shot), it arms the one-shot to fire at once (a
; TSC deadline of 1, long past; a LAPIC initial count of 1) and marks
; Cpu::timer_armed ([gs:144]), with interrupts masked from the save of
; RFLAGS to its restore, so that the preemption check runs. [gs:24] is
; Cpu::lapic, 0x380 the LAPIC timer's initial count (in x2APIC mode,
; gX2apic, its MSR 838h, one WRMSR), 6E0h IA32_TSC_DEADLINE
; (stub_x64.cc static_asserts these). Uses rax, rcx, rdx, r11 and one word
; of stack (PUSHFQ). POPFQ puts IF back as it was.
ThreadWakeKick:
  mov r11, [gs:16]
  cmp rsp, r11
  jae .thread
  sub r11, [rel gIsrStackBytes]
  cmp rsp, r11
  jae .done
.thread:
%ifdef KRAKEN_TLB_KICK_TEST  ; TLB_KICK_TEST=1 (build.sh): no kick from thread context (the staleness probe's "T2")
  jmp .done
%endif
  mov eax, [rel gTimerMode]
  test eax, eax
  jz .done
  pushfq
  cli
  cmp dword [rel gTimerMode], 1
  jne .lapic
  mov ecx, 0x6E0
  mov eax, 1
  xor edx, edx
  wrmsr
  jmp .armed
.lapic:
  cmp byte [rel gX2apic], 0
  jne .x2apic
  mov r11, [gs:24]
  mov dword [r11 + 0x380], 1
  jmp .armed
.x2apic:
  mov ecx, 0x838
  mov eax, 1
  xor edx, edx
  wrmsr
.armed:
  mov qword [gs:144], 1
  popfq
.done:
  ret
; ThreadTimerArm(rcx: deadline), ThreadTimerDisarm(): the slices' one-shot
; (thread_x64.h), Microsoft convention (called from C++ with no
; KRAKEN_SCC_ABI), with interrupts masked (the scheduler, an interrupt's
; end). Nothing when gTimerMode is 0 (a tick build's tick owns the timer).
; Arm: mode 1, IA32_TSC_DEADLINE (MSR 6E0h) := deadline (one WRMSR); mode 2,
; the LAPIC one-shot's initial count := (deadline - now) * gTickCount /
; (gTicksPerSecond / 10000), at least 1 and at most FFFFFFFFh, 1 when the
; deadline has passed (now = RDTSC), in the mode gX2apic names: Cpu::lapic
; ([gs:24]) + 380h (one MOV) or MSR 838h (one WRMSR, high half 0;
; SDM Vol. 3A §13.12.1.2). Then Cpu::timer_armed ([gs:144]) := 1. Disarm: only when
; timer_armed is set, the same register := 0, then timer_armed := 0.
; stub_x64.cc static_asserts the offsets, the MSRs and kTickHz = 10000;
; 346DC5D63886594Bh / 2^75 is 1 / 10000 rounded up (the per-tick divide).
; Uses rax, rcx, rdx, r8 (volatile under the convention).
; While a restartable sequences' fallback pass is live on this CPU
; (Cpu::rseq_fb_act, RSEQ_FB_ACT; entry.asm, .rseq_pass) both return at
; once: the pass owns the one-shot, and its end (RseqFbEntry, entered as
; vector 32) re-arms what the queue holds by then.
RSEQ_FB_ACT equ 936
; Uses rax, rcx, rdx, r8 (volatile under the convention).
ThreadTimerArm:
%ifndef KRAKEN_RSEQ_NEG_FB_ARM_THROUGH  ; RSEQ_NEG=fb_arm_through (build.sh): no guard
  cmp qword [gs:RSEQ_FB_ACT], 0
  jne .done
%endif
  mov eax, [rel gTimerMode]
  test eax, eax
  jz .done
  cmp eax, 1
  jne .lapic
  mov eax, ecx
  mov rdx, rcx
  shr rdx, 32
  mov ecx, 0x6E0
  wrmsr
  jmp .armed
.lapic:
  rdtsc
  shl rdx, 32
  or rax, rdx
  sub rcx, rax
  jbe .one
  mov rax, 0x346DC5D63886594B
  mul qword [rel gTicksPerSecond]
  mov r8, rdx
  shr r8, 11
  mov eax, [rel gTickCount]
  imul rcx, rax
  mov rax, rcx
  xor edx, edx
  div r8
  test rax, rax
  jz .one
  mov ecx, 0xFFFFFFFF
  cmp rax, rcx
  cmova rax, rcx
  jmp .write
.one:
  mov eax, 1
.write:
  cmp byte [rel gX2apic], 0
  jne .x2apic
  mov rcx, [gs:24]
  mov [rcx + 0x380], eax
  jmp .armed
.x2apic:
  mov ecx, 0x838
  xor edx, edx
  wrmsr
.armed:
  mov qword [gs:144], 1
.done:
  ret

ThreadTimerDisarm:
%ifndef KRAKEN_RSEQ_NEG_FB_ARM_THROUGH
  cmp qword [gs:RSEQ_FB_ACT], 0
  jne .done
%endif
  mov eax, [rel gTimerMode]
  test eax, eax
  jz .done
  cmp qword [gs:144], 0
  je .done
  cmp eax, 1
  jne .lapic
  mov ecx, 0x6E0
  xor eax, eax
  xor edx, edx
  wrmsr
  jmp .disarmed
.lapic:
  cmp byte [rel gX2apic], 0
  jne .x2apic
  mov rcx, [gs:24]
  mov dword [rcx + 0x380], 0
  jmp .disarmed
.x2apic:
  mov ecx, 0x838
  xor eax, eax
  xor edx, edx
  wrmsr
.disarmed:
  mov qword [gs:144], 0
.done:
  ret

; CfgWrite16Readback(rdi: p, si: v) -> the word at p read back: stores v
; to the word at p (MOV), reads the word at p (MOVZX), then LFENCE. For a
; configuration register through ECAM, mapped uncached: the read goes out
; after the write (program order, SDM Vol. 3A §13.3, UC), and no later
; instruction (the caller's STI included) executes before the read has
; completed locally (SDM Vol. 2A, LFENCE). The read's completion is the
; platform's 7.2.2 method (PCIe 6.0 7.2.2) for completing the write. No
; device facts: the caller gives the address and the value.
CfgWrite16Readback:
  mov [rdi], si
  movzx eax, word [rdi]
  lfence
  ret

; ---------------------------------------------------------------------
; PCI configuration space (ECAM), MSI-X table, I/O APIC and BAR register
; accesses. Each routine is one access (or
; one fixed group of accesses) at an address and with a value the caller
; gives: no device facts. Every page these reach is mapped uncached
; (MapUncached, MapDeviceRegisters), so each access is performed, in
; program order (SDM Vol. 3A §13.3, UC), as one aligned general-register load
; or store of at most 32 bits (PCIe 6.0 7.2.2: ECAM accesses of at most a
; DWORD, naturally aligned).
;
; Completion (a platform premise, PCIe 6.0 7.2.2): on a supported
; platform an ECAM store is not complete, as the processor sees it, until
; its Configuration Write has completed (the processor treats the range as
; non-posted, or the host bridge holds the write). Under either method a UC
; load issued after it is issued only once the write completed (under the
; second the read-back is redundant, and harmless), and LFENCE (Vol. 2A) keeps
; every later instruction until that load's data has returned: each Cfg*
; routine's access has completed before the routine returns, and two
; configuration requests (which the fabric may otherwise reorder, PCIe 6.0
; Table 2-4: a Non-Posted Request may pass another) reach the function in
; the order of the calls.

; CfgRead8/16/32(rdi: p) -> the byte/word/dword at p (MOVZX or MOV), then
; LFENCE: what follows runs after the read completed.
CfgRead8:
  movzx eax, byte [rdi]
  lfence
  ret
CfgRead16:
  movzx eax, word [rdi]
  lfence
  ret
CfgRead32:
  mov eax, [rdi]
  lfence
  ret

; CfgWrite32Readback(rdi: p, esi: v) -> the dword at p read back: stores v
; (MOV), reads the dword at p (MOV), then LFENCE; as CfgWrite16Readback.
CfgWrite32Readback:
  mov [rdi], esi
  mov eax, [rdi]
  lfence
  ret

; CfgWrite16Verify(rdi: p, si: v, dx: mask, rcx: got) -> 1 if the word at p
; read back has its bits under mask equal to v's, else 0: stores v to the
; word at p (MOV) once, reads the word at p (MOVZX) once, then LFENCE; the
; read goes to the word at got unless got is 0. The mask leaves out the
; register's read-only and reserved bits. Under the completion premise
; above the read returns the register as the write left it, so a read that
; differs is a register that does not take the write (a bit the function
; hardwires, or a function that is gone and reads all ones), not one slow
; to take it: it is not written again, and the caller reports it. No wait.
CfgWrite16Verify:
  mov [rdi], si
  movzx eax, word [rdi]
  lfence
  test rcx, rcx
  jz .compare
  mov [rcx], ax
.compare:
  xor si, ax
  xor eax, eax
  test si, dx
  setz al
  ret

; CfgWrite32Verify(rdi: p, esi: v, edx: mask) -> 1 if the dword at p read
; back has its bits under mask equal to v's, else 0; as CfgWrite16Verify,
; for a dword, with no copy of the read.
CfgWrite32Verify:
  mov [rdi], esi
  mov eax, [rdi]
  lfence
  xor esi, eax
  xor eax, eax
  test esi, edx
  setz al
  ret

; MmioRead32(rdi: p) -> the dword at p; MmioWrite32(rdi: p, esi: v): one
; MOV store. For BAR registers (posted writes): posted writes are not passed
; by later posted writes or reads on the path (PCIe 6.0 Table 2-4).
MmioRead32:
  mov eax, [rdi]
  ret
MmioWrite32:
  mov [rdi], esi
  ret

; MmioRead8/16(rdi: p) -> the byte/word at p (MOVZX); MmioWrite8/16(rdi: p,
; sil/si: v): one MOV store. As MmioRead32/MmioWrite32, for registers of
; those widths.
MmioRead8:
  movzx eax, byte [rdi]
  ret
MmioRead16:
  movzx eax, word [rdi]
  ret
MmioWrite8:
  mov [rdi], sil
  ret
MmioWrite16:
  mov [rdi], si
  ret

; MmioSelectRead32(rdi: sel, rsi: win, edx: v) -> the dword at win after v
; was stored to sel: a select/window pair in one routine. The window read is
; a Read Request, which does not pass the posted select write (PCIe 6.0
; Table 2-4).
MmioSelectRead32:
  mov [rdi], edx
  mov eax, [rsi]
  ret

; MmioRead32Drain(rdi: p) / MmioRead8Drain(rdi: p) -> the dword/byte at p,
; then LFENCE: the read does not pass the earlier posted writes on its path,
; and nothing after the call (an ECAM access included) runs before its data
; returned; and two such reads do not overlap.
MmioRead32Drain:
  mov eax, [rdi]
  lfence
  ret
MmioRead8Drain:
  movzx eax, byte [rdi]
  lfence
  ret

; MsixEntryProgram(rdi: entry, esi: address low, edx: address high, ecx:
; data): one MSI-X table entry (16 bytes: address low, high, data, vector
; control), masked first (vector control bit 0 set, the other bits kept),
; then the address and data written, then unmasked, then vector control read
; back and LFENCE. Changing an unmasked entry's address or data is undefined
; (PCIe 6.0 6.1.4.5), so the mask comes first, inside the routine. All
; aligned full-DWORD posted writes, kept in order on the path; the final
; read does not pass them, so they have landed before the caller's next
; (configuration) access.
MsixEntryProgram:
  mov eax, [rdi + 12]
  or eax, 1
  mov [rdi + 12], eax
  mov [rdi], esi
  mov [rdi + 4], edx
  mov [rdi + 8], ecx
  and eax, ~1
  mov [rdi + 12], eax
  mov eax, [rdi + 12]
  lfence
  ret

; IoApicRead(rdi: base, esi: reg) -> the register's value: IOREGSEL (base)
; := reg, then IOWIN (base + 10h) read. IoApicWrite(rdi: base, esi: reg,
; edx: v): IOREGSEL := reg, then IOWIN := v. A select and its window access
; in one routine, in program order (UC). Nothing keeps another CPU's pair
; from falling between them: the one caller (MaskIoApics) runs before the
; other CPUs start, and a caller once they run must hold a lock around the
; pair.
IoApicRead:
  mov [rdi], esi
  mov eax, [rdi + 10h]
  ret
IoApicWrite:
  mov [rdi], esi
  mov [rdi + 10h], edx
%ifndef KRAKEN_IOAPIC_NEG_NO_RET  ; IOAPIC_TEST=no_ret: the test build without it
  ret
%endif
; OnceTry32(rdi: p) -> 1 if this call changed the dword at p from 0 to 1,
; else 0 (one XCHG of 1). A once-flag: of the CPUs that call it, exactly one
; gets 1 (locked instructions have one total order, SDM §11.2.2), and
; nothing after the call is performed before the XCHG (SDM §11.2.2).
OnceTry32:
  mov eax, 1
  xchg [rdi], eax
  xor eax, 1
  ret

; OrdStore32(rdi: p, esi: v): the dword at p := v (one MOV store). Writes are
; not reordered with older reads nor with other writes (SDM §11.2.2), so
; every access before the call is seen before the store.
OrdStore32:
  mov [rdi], esi
  ret

; Xchg8(rdi: p, sil: v) -> the byte at p before (one XCHG; locked with a
; memory operand, SDM §11.1.2.1). Reads and writes after it are not
; reordered with it (SDM §11.2.2), and it waits for every earlier access.
Xchg8:
  mov eax, esi
  xchg [rdi], al
  movzx eax, al
  ret

; Load8(rdi: p) -> the byte at p (one MOVZX load; an aligned byte access is
; atomic, SDM §11.1.1). Orders nothing by itself: a caller that needs it after an
; earlier store calls OrdMfence first.
Load8:
  movzx eax, byte [rdi]
  ret

; OrdMfence(): MFENCE. Every load and store before it is globally visible
; before any load or store after it (Vol. 2B MFENCE), the uncached ones
; included.
OrdMfence:
  mfence
  ret

; WcFence(): SFENCE, at the end of a routine that wrote the write-combining
; framebuffer (debug.h, write_combining_fence). WC writes wait in the WC
; buffers, which are not snooped
; (Intel SDM Vol. 3A (253668-090US) §14.3.1); a partly filled buffer may
; wait until the next serializing event, SFENCE among them (SDM §14.3,
; Write Combining). SFENCE serializes every store before it
; (SDM §11.2.5), so they are in memory before any store after it.
WcFence:
  sfence
  ret

; Wbinvd(): WBINVD. Every modified line of the internal caches written back
; to memory, then the caches invalidated (SDM §14.5.5); it is a serializing
; instruction (SDM §11.3), so every earlier store is done before it returns.
; For a device that does not snoop (board_check_x64.cc, RunDmaTest).
Wbinvd:
  wbinvd
  ret

; Xadd32(rdi: p, esi: d) -> the dword at p before; the dword at p += d (one
; LOCK XADD: locked, so one total order with every locked instruction,
; SDM §11.2.2, and reads and writes are not reordered with it).
Xadd32:
  mov eax, esi
  lock xadd [rdi], eax
  ret

%ifdef KRAKEN_DOMAINS_K6
        global CfgUpdate16OrGone
; CfgUpdate16OrGone(rdi: p, si: clear, dx: set) -> the word at p read back:
; reads the word at p; if it reads all ones (FFFFh), returns it and writes
; nothing. Otherwise stores (word & ~clear) | set once and reads the word
; once. Then LFENCE. Used only by the DOMAINS K6 teardown, on registers whose
; reserved bits read 0 for a present function (Command 15:11, MSI and MSI-X
; Message Control: PCI Express 6.0, RsvdP fields), so that FFFFh
; there means the function is not answering (a configuration read that
; completed with no data reads as all ones, PCI Express 6.0). The caller tells the
; outcomes apart by the value returned: FFFFh is "not answering" (and if
; it was the first read, nothing was written: a value made from an
; all-ones read could turn bits on); otherwise the bits under clear must
; read 0 and those under set 1, or the function did not take the write
; (stuck). One write and one read back, as CfgWrite16Verify: no wait.
CfgUpdate16OrGone:
  movzx esi, si            ; the upper halves of 16-bit arguments are not
  movzx edx, dx            ; defined by the ABI: the masks below are 16 bits
  movzx eax, word [rdi]
  cmp ax, 0FFFFh
  je .done
  mov ecx, esi
  not ecx
  and eax, ecx
  or eax, edx
  mov [rdi], ax
  movzx eax, word [rdi]
.done:
  lfence
  ret
%endif

; LendFind(rdi: q) -> the state word at q - 16 if q is the cells of a
; lendable buffer, else 0 (devmem_x64.cc FindLendable): q page-aligned,
; gLendPoolLo < q, q - gLendPoolLo < gLendPoolBytes, and bit i of
; gLendHeads, i = (q - gLendPoolLo) / 4096 - 1, set. Plain MOV loads: the
; bitmap word and the state word are aligned quadwords
; (Intel SDM Vol. 3A (253668-090US) §11.1.1); the bit is set by ln_try's
; LOCK CMPXCHG (LendPublish) after the state word's store, and reads are not
; reordered with other reads (SDM §11.2.2), so a set bit read here is
; followed by a state word read no older than that store.
; LendFindCells(rdi: q) -> the cell count at q - 32 under the same test, else
; 0 (accept, pass_n): the count is written before the bit (LendPublish) and
; never again, and is never 0 (ln_try refuses k = 0). One body, two entries
; by a macro: each loads only its own word on the hit path.
; Change rax, rcx, rdx, r8.
LendFind:
  test edi, 0FFFh
  jnz .no
  mov rdx, rdi
  sub rdx, [gLendPoolLo]
  jbe .no
  cmp rdx, [gLendPoolBytes]
  jae .no
  shr rdx, 12
  dec rdx
  mov r8, rdx
  shr r8, 6
  mov rcx, [gLendHeads]
  mov rcx, [rcx + r8*8]
  bt rcx, rdx
  jnc .no
  mov rax, [rdi - 16]
  ret
.no:
  xor eax, eax
  ret
LendFindCells:
  test edi, 0FFFh
  jnz .no
  mov rdx, rdi
  sub rdx, [gLendPoolLo]
  jbe .no
  cmp rdx, [gLendPoolBytes]
  jae .no
  shr rdx, 12
  dec rdx
  mov r8, rdx
  shr r8, 6
  mov rcx, [gLendHeads]
  mov rcx, [rcx + r8*8]
  bt rcx, rdx
  jnc .no
  mov rax, [rdi - 32]
  ret
.no:
  xor eax, eax
  ret

; LendStateSwap(rdi: p, rsi: was, rdx: now) -> 1 if the quadword at p was
; `was` and is now now | gLendCycle, else 0 (devmem_x64.cc SetState). The
; cycle is a plain MOV load; the swap one LOCK CMPXCHG (locked: no read or
; write is reordered with it, Intel SDM Vol. 3A (253668-090US) §11.2.2).
; Changes rax, rdx.
LendStateSwap:
  or rdx, [gLendCycle]
  mov rax, rsi
  lock cmpxchg [rdi], rdx
  sete al
  movzx eax, al
  ret

; The arguments (devmem_x64.cc, LendPublishArgs), naturally aligned quadwords.
%define LP_BASE 0
%define LP_BYTES 8
%define LP_OWNER 16
%define LP_CELLS 24
%define LP_STATE 32
%define LP_HEADS 40
%define LP_BIT 48

; LendPublishZero(rdi: args), ln_try without the device's lock (no K6):
; REP STOSQ zeroes [base, base + bytes) (bytes a multiple of 4096; DF is clear,
; SysV at every call, and the interrupt stubs clear it before C, entry.asm),
; then LendPublish. LendZeroAcquire(rdi: base, rsi: bytes, rdx: lock), ln_try
; with K6: the same zero fill, then SpinAcquireCounted32(lock) (smp_ord_x64.asm),
; so the fill is not under the lock and the hold does not grow with the size.
; String operations are not reordered with other stores
; (Intel SDM Vol. 3A (253668-090US) §11.2.4.1, principle 3), so the zeros
; are before LendPublish's stores and its locked OR. Change rax, rcx, rdx,
; rsi, rdi, r8.
LendPublishZero:
  mov rsi, rdi
  mov rdi, [rsi + LP_BASE]
  mov rcx, [rsi + LP_BYTES]
  shr rcx, 3
  xor eax, eax
  rep stosq
  mov rdi, rsi
  jmp LendPublish
LendZeroAcquire:
  mov r8, rdx
  mov rcx, rsi
  shr rcx, 3
  xor eax, eax
  rep stosq
  mov rdi, r8
  jmp SpinAcquireCounted32

; LendDropZeroAcquire(rdi: q, rsi: lock), devmem_x64.cc DropToReserved after
; its swap to Reserved won: zeroes q's cells, [q, q + roundup(8 * cells, 4096)),
; the count read here at q - 32 (LendPublish's, never rewritten; the caller
; found q by LendFind/LendFindCells, and reads are not reordered with reads,
; Intel SDM Vol. 3A (253668-090US) §11.2.2), by REP STOSQ (DF clear, as
; above), then SpinAcquireCounted32(lock). The zeros are before the
; acquire's XCHG and every store after it (string operations are not
; reordered with other stores, SDM §11.2.4.1, principle 3).
; Change rax, rcx, rdx, rsi, rdi, r8.
LendDropZeroAcquire:
  mov rcx, [rdi - 32]
  shl rcx, 3
  add rcx, 4095
  and rcx, -4096
  shr rcx, 3
  xor eax, eax
  rep stosq
  mov rdi, rsi
  jmp SpinAcquireCounted32

; LendPublish(rdi: args): ln_try's buffer published, its cells already zeroed
; (LendPublishZero or LendZeroAcquire): the record's base and bytes at the
; header page (base), the owner at q - 24, the cell count at q - 32 and the
; state ORed with gLendCycle at q - 16 (q = base + 4096); then the header
; page's bit ORed into its gLendHeads word by LOCK CMPXCHG, again from the
; value read until it succeeds. Writes are not reordered with other writes
; nor with the locked instruction (Intel SDM Vol. 3A (253668-090US) §11.2.2),
; so a reader that sees the bit (LendFind's load) and then reads the words
; sees these values (reads are not reordered with other reads, SDM §11.2.2).
; Change rax, rcx, rdx, rsi, rdi, r8.
LendPublish:
  mov rsi, rdi
  mov rdi, [rsi + LP_BASE]
  mov [rdi], rdi
  mov rax, [rsi + LP_BYTES]
  mov [rdi + 8], rax
  lea r8, [rdi + 4096]
  mov rax, [rsi + LP_OWNER]
  mov [r8 - 24], rax
  mov rax, [rsi + LP_CELLS]
  mov [r8 - 32], rax
  mov rax, [rsi + LP_STATE]
  or rax, [gLendCycle]
  mov [r8 - 16], rax
  mov rdi, [rsi + LP_HEADS]
  mov rdx, [rsi + LP_BIT]
  mov rax, [rdi]
.again:
  mov rcx, rax
  or rcx, rdx
  lock cmpxchg [rdi], rcx
  jnz .again
  ret

; SlotWindowMark() -> rax: the slot window's high-water mark (gSlotWindowBounds + 8), the one reader of
; the mark outside the slot tests (DOMAINS, the kill's hand-off walk, domain_x64.cc). One MOV, so a
; caller's later reads of a TCB below it come after it (reads are not reordered with other reads, as for
; IsSlotTcb above). Its only writer is SlotChunkPublish (smp_ord_x64.asm), which stores it
; once the chunk's pages are mapped, so every slot below it is mapped; a slot a CPU's cache holds reads
; state 0. At the file's end, so that no line above moves.
        global SlotWindowMark
SlotWindowMark:
  mov rax, [rel gSlotWindowBounds + 8]
  ret
