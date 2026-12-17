; Kraken EFI stub, x86-64: the pass routines' ordering instructions
; (DOMAINS_OPASS, build.sh; devmem_x64.cc, the pass routines). Assembled
; only for DOMAINS_OPASS images. System V: arguments in rdi, rsi, rdx, rcx;
; the result in rax; only rax, rcx, rdx, rsi, rdi, r8-r11 changed.
;
; Each memory operand is a naturally aligned quadword (or the low byte of
; one): an aligned quadword access is atomic
; (Intel SDM Vol. 3A (253668-090US) §11.1.1). XCHG with a memory operand is locked with or
; without the LOCK prefix (SDM §11.1.2.1). Reads are not reordered with
; other reads, writes not with older reads, nor with other writes (SDM §11.2.2,
; SDM §11.2.2); reads and writes are not reordered with locked
; instructions (SDM §11.2.2), and locked instructions have one total order
; (SDM §11.2.2).
        bits    64
        default rel
        section .text
        global DevPassLoad
        global DevPassStore
        global DevPassCas
        global DevPassXchg
        global DevPassXAdd
        global DevPassPublish
        global DevGenLoad
        global DevGenStore

; DevPassLoad(rdi: p) -> the quadword at p (one MOV load).
DevPassLoad:
  mov rax, [rdi]
  ret

; DevPassStore(rdi: p, rsi: v): the quadword at p := v (one MOV store).
DevPassStore:
  mov [rdi], rsi
  ret

; DevPassCas(rdi: p, rsi: expected, rdx: now) -> 1 if the quadword at p was
; *expected and is now `now` (LOCK CMPXCHG), else 0 with *expected := the
; quadword read. The store to *expected is the caller's own word.
DevPassCas:
  mov rax, [rsi]
  lock cmpxchg [rdi], rdx
  sete cl
  mov [rsi], rax
  movzx eax, cl
  ret

; DevPassXchg(rdi: p, rsi: v) -> the old quadword at p; p := v (XCHG).
DevPassXchg:
  mov rax, rsi
  xchg [rdi], rax
  ret

; DevPassXAdd(rdi: p, rsi: v) -> the old quadword at p; p += v (LOCK XADD).
DevPassXAdd:
  mov rax, rsi
  lock xadd [rdi], rax
  ret

; DevPassPublish(rdi: p, rsi: was, rdx: now, rcx: hdr) -> bit 0: the swap
; of the quadword at p from was to now won (LOCK CMPXCHG); bits 15:8: the
; byte at hdr (a consumer record's state, the low byte of its hdr word),
; read by a MOVZX after the locked instruction (SDM §11.2.2: the read is
; not reordered with it; no fence). pass_n's publishing swap and its ALIVE
; re-test.
DevPassPublish:
  mov rax, rsi
  lock cmpxchg [rdi], rdx
  sete r8b
  movzx eax, byte [rcx]
  shl eax, 8
  movzx r8d, r8b
  or eax, r8d
  ret

; DevGenLoad(rdi: p) -> the 16-bit word at p, zero-extended (one MOVZX
; load); DevGenStore(rdi: p, rsi: v): the 16-bit word at p := v (one MOV
; store). A device's generation (gDevGen): reading or writing a word aligned
; on a 16-bit boundary is atomic (SDM §11.1.1).
DevGenLoad:
  movzx eax, word [rdi]
  ret

DevGenStore:
  mov [rdi], si
  ret
