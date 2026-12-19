; Kraken EFI stub, x86-64: the domain pairs' instructions (DOMAINS, build.sh;
; dom_ord_x64.h). Each routine is one side of a pair whole: the locked
; read-modify-write and the reads after it that the pair needs are in the
; same routine. Where an argument also orders one routine against another
; (newDomain's hdr store before its push; step 4's DEAD stores before the
; cycle-count read; the kill's stamp and fence before its list reads), it
; rests on the calls being made in program order: each routine is in a
; separately assembled object, called, never inlined. Assembled for every DOMAINS image. System V (KRAKEN_SCC_ABI):
; arguments in rdi, rsi, rdx, rcx; the result in rax; only rax, rcx, rdx,
; rsi, r8 and the argument registers are changed, all caller-saved.
;
; Intel SDM Vol. 3A (253668-090US):
; - An aligned quadword access is atomic (SDM §11.1.1). Every word here
;   is a naturally aligned uint64_t of a DomRecord (domain_x64.h) or a
;   global.
; - XCHG with a memory operand is locked (SDM §11.1.2.1).
; - Reads or writes cannot be reordered with locked instructions (SDM §11.2.2,
;   SDM §11.2.3.9): every read after a LOCK CMPXCHG, LOCK XADD
;   or XCHG below is performed after it, and every store before it is
;   performed before it.
; - Locked instructions have one total order (SDM §11.2.2). Of two
;   CPUs that each do a locked write and then read the other's word, at
;   least one reads the other's write.
; - Writes are not reordered with other writes (SDM §11.2.2).
;
; Record words (domain_x64.h static_asserts): hdr 0, parent 16, budget 32,
; children 40, sibling 48, alloc[0] 128, alloc[1] 136, reserved 144,
; charge_last 160. The state is hdr bits 7:0; ALIVE is 1.

        bits    64
        default rel
        section .text
        global DomPushChild
        global DomPushChildTest
        global DomReserveCommit
        global DomAdmitAdd
        global DomGiveRetest
        global DomCycleBeginStart
        global DomCas64
        global DomXadd64
        global DomStore64
        global DomCas32
        global DomFetchOr64
        global DomFetchAnd64
        global DomZero
        global DomXchg64
        global DomLoad16
        global DomStore16

%define REC_HDR         0
%define REC_PARENT      16
%define REC_BUDGET      32
%define REC_ALLOC0      128
%define REC_ALLOC1      136
%define REC_RESERVED    144
%define REC_CHARGE_LAST 160
%define DOM_ALIVE       1

; OVER_TEST: rdi = a record. ecx := 1 if brake sum + reserved > budget,
; else 0; brake sum = charge_last + alloc[0] + alloc[1] (mod 2^64). Reads
; budget, the brake sum's words and reserved, one MOV each. Changes rcx,
; rdx, r8.
%macro OVER_TEST 0
  mov r8, [rdi + REC_BUDGET]
  mov rcx, [rdi + REC_CHARGE_LAST]
  add rcx, [rdi + REC_ALLOC0]
  add rcx, [rdi + REC_ALLOC1]
  mov rdx, [rdi + REC_RESERVED]
  cmp rcx, r8
  ja %%over                     ; brake sum > budget
  sub r8, rcx
  cmp rdx, r8
  ja %%over                     ; reserved > budget - brake sum
  xor ecx, ecx
  jmp %%done
%%over:
  mov ecx, 1
%%done:
%endmacro

; DomPushChild(rdi: &head, rsi: name, rdx: &sibling): pushes name on the
; list at head: sibling := head, then LOCK CMPXCHG head from that value to
; name, again from the value read until it succeeds (a failed CMPXCHG
; loads the current head into rax). The sibling store is before the
; locked write that publishes name (SDM §11.2.2).
DomPushChild:
  mov rax, [rdi]
.again:
  mov [rdx], rax
  lock cmpxchg [rdi], rsi
  jnz .again
  ret

; DomPushChildTest(rdi: &head, rsi: name, rdx: &sibling, rcx: &hdr) ->
; the quadword at hdr, read after the push: DomPushChild, then one MOV.
; The read is not performed before the CMPXCHG that published name
; (SDM §11.2.2); with the kill's stamp (a locked write of hdr, then a read of
; head) at least one of the two sees the other (SDM §11.2.2).
DomPushChildTest:
  mov rax, [rdi]
.again:
  mov [rdx], rax
  lock cmpxchg [rdi], rsi
  jnz .again
  mov rax, [rcx]
  ret

; DomReserveCommit(rdi: p, rsi: &r, rdx: n) -> 0 if reserved(p) was not
; *r (*r := the value read), 1 if reserved(p) went from *r to *r + n and
; the re-test passed, 2 if it went and the re-test failed (brake sum +
; reserved > budget, read after the CMPXCHG). One LOCK CMPXCHG on
; reserved, then OVER_TEST. With Admit's locked add of alloc[e] then its
; re-test (DomAdmitAdd), at least one of the two sees the other's write
; (SDM §11.2.2).
DomReserveCommit:
  mov rax, [rsi]
  lea rcx, [rax + rdx]
  lock cmpxchg [rdi + REC_RESERVED], rcx
  jnz .lost
  OVER_TEST
  lea eax, [rcx + 1]
  ret
.lost:
  mov [rsi], rax
  xor eax, eax
  ret

; DomAdmitAdd(rdi: r, rsi: w, rdx: delta) -> 1 if brake sum + reserved >
; budget for r, read after the add, else 0. LOCK XADD delta to the
; quadword at w (one of r's alloc words), then OVER_TEST. The other side
; of DomReserveCommit's pair.
DomAdmitAdd:
  lock xadd [rsi], rdx
  OVER_TEST
  mov eax, ecx
  ret

; DomGiveRetest(rdi: &parent, rsi: name, rdx: bound) -> 0 if every record
; on the parent chain from name is ALIVE, 1 if one is not, 2 if the chain
; has more than bound + 1 records. XCHG stores name into parent (a locked
; store), then the chain walk: one MOV of hdr, then one MOV of parent, per
; record. No read of the walk is performed before the XCHG (SDM §11.2.2); with
; the kill's stamp of a chain record (a locked write of hdr, then its
; walk's read of parent) at least one of the two sees the other (SDM §11.2.2).
DomGiveRetest:
  mov rcx, rsi                  ; x := name (a name is the record's address)
  xchg [rdi], rsi
  xor r8d, r8d                  ; i := 0
.walk:
  test rcx, rcx
  jz .alive
  cmp r8, rdx
  ja .bound
  mov rax, [rcx + REC_HDR]
  cmp al, DOM_ALIVE
  jne .not_alive
  mov rcx, [rcx + REC_PARENT]
  inc r8
  jmp .walk
.alive:
  xor eax, eax
  ret
.not_alive:
  mov eax, 1
  ret
.bound:
  mov eax, 2
  ret

; DomCycleBeginStart(rdi: &starts) -> the count after this CPU's add:
; LOCK XADD 1, plus 1.
DomCycleBeginStart:
  mov eax, 1
  lock xadd [rdi], rax
  inc rax
  ret

; DomCas64(rdi: p, rsi: &expected, rdx: now) -> 1 if the quadword at p was
; *expected and is now `now` (LOCK CMPXCHG), else 0 with *expected := the
; quadword read. The store to *expected is the caller's own word.
DomCas64:
  mov rax, [rsi]
  lock cmpxchg [rdi], rdx
  sete cl
  mov [rsi], rax
  movzx eax, cl
  ret

; DomXadd64(rdi: p, rsi: delta) -> the quadword at p before; LOCK XADD
; delta to it (mod 2^64).
DomXadd64:
  mov rax, rsi
  lock xadd [rdi], rax
  ret

; DomStore64(rdi: p, rsi: v): one MOV store of v to the quadword at p.
DomStore64:
  mov [rdi], rsi
  ret

; DomCas32(rdi: p, rsi: &expected, edx: now) -> 1 if the doubleword at p
; was *expected and is now `now` (LOCK CMPXCHG), else 0 with *expected :=
; the doubleword read. An aligned doubleword access is atomic (SDM §11.1.1).
DomCas32:
  mov eax, [rsi]
  lock cmpxchg [rdi], edx
  sete cl
  mov [rsi], eax
  movzx eax, cl
  ret

; DomFetchOr64(rdi: p, rsi: bits) -> the quadword at p before; it becomes
; old | bits by LOCK CMPXCHG, again from the value read until it succeeds.
DomFetchOr64:
  mov rax, [rdi]
.again:
  mov rcx, rax
  or rcx, rsi
  lock cmpxchg [rdi], rcx
  jnz .again
  ret

; DomFetchAnd64(rdi: p, rsi: mask) -> the quadword at p before; it becomes
; old & mask, the same way.
DomFetchAnd64:
  mov rax, [rdi]
.again:
  mov rcx, rax
  and rcx, rsi
  lock cmpxchg [rdi], rcx
  jnz .again
  ret

; DomZero(rdi: p, rsi: n): n quadwords from p := 0, one MOV store each, in
; address order (writes are not reordered with other writes, SDM §11.2.2; no
; string instruction, so the SDM §11.2.4 exception does not apply). n = 0 stores
; nothing.
DomZero:
  test rsi, rsi
  jz .done
.next:
  mov qword [rdi], 0
  add rdi, 8
  dec rsi
  jnz .next
.done:
  ret

; DomXchg64(rdi: p, rsi: v) -> the quadword at p before; it becomes v
; (XCHG with a memory operand is locked, SDM §11.1.2.1).
DomXchg64:
  mov rax, rsi
  xchg [rdi], rax
  ret

; DomLoad16(rdi: p) -> the 16-bit word at p, zero-extended (one MOVZX);
; DomStore16(rdi: p, si: v): the 16-bit word at p := v (one MOV). A word
; aligned on a 16-bit boundary is read and written atomically (SDM §11.1.1).
DomLoad16:
  movzx eax, word [rdi]
  ret
DomStore16:
  mov [rdi], si
  ret

%ifdef KRAKEN_DOM_SELFTEST6
; The K7a marker's release (DOM_SELFTEST=6 only; build.sh passes the
; define): DomCas128(rdi: p, rsi: lo, rdx: hi, rcx: nlo, r8: nhi) -> 1 if
; the 16 bytes at p (16-aligned) were (lo, hi) and are now (nlo, nhi), else
; 0; one LOCK CMPXCHG16B (SDM Vol. 2A, CMPXCHG8B/CMPXCHG16B: rdx:rax
; compared with m128, rcx:rbx stored if equal; a #GP if p is not 16-aligned).
; rbx is callee-saved: pushed and restored here.
        global DomCas128
DomCas128:
  push rbx
  mov rax, rsi
  mov rbx, rcx
  mov rcx, r8
  lock cmpxchg16b [rdi]
  sete al
  movzx eax, al
  pop rbx
  ret
%endif
