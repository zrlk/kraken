; Kraken EFI stub, x86-64: the spin locks' instructions (ord_x64.h). Every
; lock of the stub takes and gives its word through these routines; no C++
; atomic or inline asm is left in a lock body. Assembled for every x64
; image (build.sh). System V (KRAKEN_SCC_ABI): arguments in rdi, rsi; the
; result in rax; only rax, rdx and the argument registers are changed, all
; caller-saved.
;
; Intel SDM Vol. 3A (sdm3a_090.txt):
; - An aligned doubleword or quadword access is atomic (11.1.1, :17594,
;   :17597). Every lock word is a naturally aligned uint32_t or uint64_t.
; - XCHG with a memory operand is locked, with or without the LOCK prefix
;   (11.1.2.1, :17648, :17689); locked instructions have one total order
;   (11.2.2, :17926). So of the CPUs that exchange 1 into a free word,
;   exactly one reads 0: that one holds the lock.
; - Reads or writes cannot be reordered with locked instructions (11.2.2,
;   :17904): no access of the critical section is performed before the
;   XCHG that took the lock.
; - Writes are not reordered with older reads (:17893) nor with other
;   writes (:17894): the plain MOV that frees the word is seen by every CPU
;   after every access of the critical section.
; - PAUSE is the spin-wait hint (:20386); the waiting loop's CMP is a plain
;   read that orders nothing: the lock is taken only by the XCHG after it.
; - CLI clears IF, STI sets it (7.8.1, :12347); IF = 0 inhibits maskable
;   interrupts on this CPU.

        bits    64
        default rel
        section .text
        global SpinAcquire32
        global SpinRelease32
        global SpinAcquire64
        global SpinRelease64
        global SpinTry64
        global CasTry32
        global CasTry64
        global OrdLoad32
        global OrdLoad64
        global IrqSaveCli
        global IrqRestore
        global SpinAcquireIrq32
        global SpinReleaseIrq32
        global SpinTryIrq64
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

; CfgWrite16Readback(rdi: p, si: v) -> the word at p read back: stores v
; to the word at p (MOV), reads the word at p (MOVZX), then LFENCE. For a
; configuration register through ECAM, mapped uncached: the read goes out
; after the write (program order, Vol. 3A 13.3, UC), and no later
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
; program order (Vol. 3A 13.3, UC), as one aligned general-register load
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

; CfgWrite16Verify(rdi: p, si: v, dx: mask) -> the word at p read back:
; stores v to the word at p (MOV) once, then reads the word at p (MOVZX)
; until its bits under mask equal v's (PAUSE between reads), then LFENCE.
; The mask leaves out the register's read-only and reserved bits. A plain
; wait: no deadline. Under the completion premise above the first read
; already returns the register as written; the loop makes the value, not
; only the completion, what the caller waits for. A register that never
; reads back as written holds the caller here for good, by design: a bit
; the function hardwires (Bus Master Enable on a function that never
; masters), or a function that is gone (its reads return all ones, so
; clearing a bit never reads back clear).
CfgWrite16Verify:
  mov [rdi], si
.read:
  movzx eax, word [rdi]
  mov ecx, eax
  xor cx, si
  test cx, dx
  jz .done
  pause
  jmp .read
.done:
  lfence
  ret

; CfgWrite32Verify(rdi: p, esi: v, edx: mask) -> the dword at p read back;
; as CfgWrite16Verify, for a dword.
CfgWrite32Verify:
  mov [rdi], esi
.read:
  mov eax, [rdi]
  mov ecx, eax
  xor ecx, esi
  test ecx, edx
  jz .done
  pause
  jmp .read
.done:
  lfence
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
; OnceTry32(rdi: p) -> 1 if this call changed the dword at p from 0 to 1,
; else 0 (one XCHG of 1). A once-flag: of the CPUs that call it, exactly one
; gets 1 (locked instructions have one total order, 11.2.2 :17926), and
; nothing after the call is performed before the XCHG (:17904).
OnceTry32:
  mov eax, 1
  xchg [rdi], eax
  xor eax, 1
  ret

; OrdStore32(rdi: p, esi: v): the dword at p := v (one MOV store). Writes are
; not reordered with older reads (:17893) nor with other writes (:17894), so
; every access before the call is seen before the store.
OrdStore32:
  mov [rdi], esi
  ret

; Xchg8(rdi: p, sil: v) -> the byte at p before (one XCHG; locked with a
; memory operand, 11.1.2.1 :17648). Reads and writes after it are not
; reordered with it (:17904), and it waits for every earlier access.
Xchg8:
  mov eax, esi
  xchg [rdi], al
  movzx eax, al
  ret

; Load8(rdi: p) -> the byte at p (one MOVZX load; an aligned byte access is
; atomic, 11.1.1). Orders nothing by itself: a caller that needs it after an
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
