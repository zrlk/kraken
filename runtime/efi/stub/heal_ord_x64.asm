; Kraken EFI stub, x86-64: the instructions of the heal's and the phase
; word's shared accesses (heal_ord_x64.h): slot 38's leaf (heal_x64.cc), its
; cycle publisher, and the phase word's readers and publisher (runtime_x64.h).
; No C++ atomic or inline asm is left at these sites. Assembled for every x64
; image with DOMAINS=1 or COLOURS=1 (build.sh), the images heal_x64.cc is in.
; System V (KRAKEN_SCC_ABI): arguments in rdi, rsi, rdx, rcx, r8; the result
; in rax (rax:rdx for HealCas128); only rax, rcx, rdx, r11 and the argument
; registers are changed, all caller-saved.
;
; Leaf-safe: every routine is a leaf (no call, no jump out) and changes rsp
; only by its own balanced push and pop of at most one quadword (HealCas128's
; rbx, HealIrqSave's and HealIrqRestore's flags). So a call from HealLeaf
; adds at most 16 bytes (the return address and that quadword) to the
; leaf's static frame on the unit's stack (heal_x64.h; build.sh heal_check).
;
; Intel SDM Vol. 3A (253668-090US; cites as in ord_x64.asm):
; - An aligned doubleword or quadword access is atomic (SDM §11.1.1). Every
;   word here is naturally aligned (the leaf refuses a misaligned slot; a
;   pair slot is 16-aligned).
; - LOCK CMPXCHG, LOCK CMPXCHG16B, LOCK OR, LOCK AND, LOCK INC and LOCK BTS
;   are locked (SDM §11.1.2.2); locked instructions have one total order and
;   reads or writes are not reordered with them (SDM §11.2.2). So the heal's
;   write-back is ordered after its loads of the phase word and the cycle.
; - Reads are not reordered with other reads (SDM §11.2.2): a plain MOV load
;   is an acquire load. Writes are not reordered with older reads nor with
;   other writes (SDM §11.2.2): a plain MOV store is a release store, and the
;   descriptor's words HealCycleBegin stores before the open bit are seen by
;   every CPU that sees the open bit.
; - CLI clears IF (SDM §7.8.1); POPFQ restores IF with the other flags.
; - An interrupt, NMI included, is taken only at an instruction boundary, so
;   an INC without LOCK is one step for every handler on its own CPU; it is
;   not atomic against another CPU (no LOCK), so it is used only on a word
;   that one CPU alone writes.

        bits    64
        default rel
        section .text
        global HealLoad32
        global HealLoad64
        global HealStore64
        global HealOr64
        global HealAnd64
        global HealInc64
        global HealIncLocal64
        global HealCas64
        global HealCas128
        global HealBts64
        global HealIrqSave
        global HealIrqRestore

; HealLoad32(p): *p, one MOV (acquire).
HealLoad32:
  mov eax, [rdi]
  ret

; HealLoad64(p): *p, one MOV (acquire).
HealLoad64:
  mov rax, [rdi]
  ret

; HealStore64(p, v): *p := v, one MOV (release).
HealStore64:
  mov [rdi], rsi
  ret

; HealOr64(p, bits): *p |= bits, LOCK OR (the open bit's set).
HealOr64:
  lock or [rdi], rsi
  ret

; HealAnd64(p, mask): *p &= mask, LOCK AND (the open bit's clear).
HealAnd64:
  lock and [rdi], rsi
  ret

; HealInc64(p): *p += 1, LOCK INC (a count; nothing is ordered by it).
HealInc64:
  lock inc qword [rdi]
  ret

; HealIncLocal64(p): *p += 1, INC without LOCK: a word only this CPU writes
; (the heal's per-CPU counts); one instruction, so no handler on this CPU
; sees it half done, and an aligned quadword store is never torn for a
; reader (SDM §11.1.1). Nothing is ordered by it.
HealIncLocal64:
  inc qword [rdi]
  ret

; HealCas64(p, expected, v): the old *p; *p := v if it was expected
; (LOCK CMPXCHG). The caller tests old == expected.
HealCas64:
  mov rax, rsi
  lock cmpxchg [rdi], rdx
  ret

; HealCas128(p, lo, hi, nlo, nhi): p 16-aligned; the old 16 bytes as
; {lo, hi} in rax:rdx; they become (nlo, nhi) if they were (lo, hi)
; (LOCK CMPXCHG16B). The caller tests old == (lo, hi).
HealCas128:
  push rbx
  mov rax, rsi
  mov rbx, rcx
  mov rcx, r8
  lock cmpxchg16b [rdi]
  pop rbx
  ret

; HealBts64(m, k): bit k of the bitmap m set by LOCK BTS on the quadword
; m[k / 64]; the bit's old value (0 or 1).
HealBts64:
  mov rax, rsi
  shr rax, 6
  and esi, 63
  lock bts [rdi + rax * 8], rsi
  setc al
  movzx eax, al
  ret

; HealIrqSave(): rflags, then CLI.
HealIrqSave:
  pushfq
  pop rax
  cli
  ret

; HealIrqRestore(rflags): rflags restored by POPFQ (IF with it).
HealIrqRestore:
  push rdi
  popfq
  ret
