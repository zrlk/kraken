; Kraken EFI stub, x86-64: the timer library's ordering steps (insert,
; cancel, end of pass, clear and revoke), for the library's kernel-test form
; (TIMER_SELFTEST=4, timer_lib_x64.cc). Each routine is one whole step of
; the protocol: every store or locked operation, the barrier and the loads
; that must come after it are here, in this order, and the C++
; caller sees only the value returned. No C++ access of these words orders
; anything. System V (KRAKEN_SCC_ABI): arguments in rdi, rsi, rdx, rcx, r8,
; r9; the result in rax; only rax and the argument registers, r10 and r11
; are changed, all caller-saved. Assembled only for TIMER_SELFTEST=4
; images (build.sh).
;
; - An aligned quadword access is atomic (Intel SDM Vol. 3A (253668-090US) §11.1.1).
;   Every word here is a naturally aligned uint64_t.
; - Reads or writes are not reordered with locked instructions
;   (Intel SDM Vol. 3A (253668-090US) §11.2.2): a locked operation is itself
;   the full barrier. The insert's barrier is the push (Cas64, a LOCK
;   CMPXCHG, timer_lib_x64.cc's TlInsert), so its tail adds none; the revoke
;   is a LOCK OR, then its load. The cancel and the end of pass have plain
;   stores before their loads, so each needs MFENCE, which orders every
;   earlier load and store before every later one (Vol. 2B MFENCE).
; - Loads are not reordered with other loads, and stores not with older
;   stores (Intel SDM Vol. 3A (253668-090US) §11.2.2): a MOV load is an acquire load and a MOV store a
;   release store on this CPU, which is what 5.4's MP edge needs.

; The slot's flags bits (timer_lib_x64.h checks each: static_assert).
TL_REVOKED      equ 2
; A TlScan entry (timer_lib_x64.h): address, mode, aux, pad.
TL_SCAN_BYTES   equ 32
TL_SCAN_ADDR    equ 0
TL_SCAN_MODE    equ 8
TL_SCAN_AUX     equ 16

global TlInsertTail
global TlCancelTail
global TlEndPass
global TlRevokeRecheck

section .text

; TlInsertTail(rdi: flags, rsi: armed, rdx: bound, rcx: w) -> rax: bit 0
; "unpark T_c", bit 1 "the slot is revoked". TIMER.md 5.1 steps 5 and 6,
; after the node's push (the push's LOCK CMPXCHG is the barrier): the wake
; test on armed_c (an acquire load) and bound_c, then the re-read of the
; flags of the slot the node was pushed into (TM1).
TlInsertTail:
  mov r8, [rsi]
  mov r9, [rdx]
  xor eax, eax
  test r8, r8
  jnz .flags
  test r9, r9
  jz .wake
  shr rcx, 3
  cmp rcx, r9
  jae .flags
.wake:
  mov eax, 1
.flags:
  mov r10, [rdi]
  test r10, TL_REVOKED
  jz .done
  or eax, 2
.done:
  ret

; TlCancelTail(rdi: cancelled, rsi: due, rdx: armed, rcx: bound) -> rax: 1
; "unpark T_c". TIMER.md 5.1 Cancel: the node cancelled, the slot's due 0
; ("visit now"), the full fence (MFENCE: both stores are plain), then 1 when
; armed_c is 0 and bound_c is not.
TlCancelTail:
  mov qword [rdi], 1
  mov qword [rsi], 0
  mfence
  mov r9, [rdx]
  mov r10, [rcx]
  xor eax, eax
  test r9, r9
  jnz .done
  test r10, r10
  jz .done
  mov eax, 1
.done:
  ret

; TlEndPass(rdi: armed, rsi: bound, rdx: d, rcx: scan, r8: n, r9: clock)
; -> rax: the index of the first scan entry showing work, or -1. TIMER.md
; 5.4 steps 1 to 4: bound_c := d, armed_c := 0 (release), the full fence,
; then the whole rescan. Entry modes: 0 the word is not 0 (an inbox); 1 the
; word is at most clock (a due word); 3 the word is a pointer (an owner's
; claims): when it is not 0, the word at pointer + aux (claim[c]) is loaded
; and not 0 means work. Every word is loaded after the fence.
TlEndPass:
%ifdef TL_NEG_NO_BOUND_STORE
  ; TIMER_NEG=no_bound_store: bound_c is stored only while it is 0, so a
  ; later pass leaves the first value stale.
  cmp qword [rsi], 0
  jne .stored
%endif
  mov [rsi], rdx
.stored:
  mov qword [rdi], 0
  mfence
%ifdef TL_NEG_NO_RESCAN
  mov rax, -1  ; TIMER_NEG=no_rescan: park without the rescan
  ret
%endif
  xor r10d, r10d
.loop:
  cmp r10, r8
  jae .none
  mov r11, r10
  shl r11, 5
  mov rax, [rcx + r11 + TL_SCAN_ADDR]
  mov rdx, [rcx + r11 + TL_SCAN_MODE]
  mov rax, [rax]
  cmp rdx, 1
  je .due
  cmp rdx, 3
  je .pointer
  test rax, rax
  jnz .found
  jmp .next
.due:
  cmp rax, r9
  jbe .found
  jmp .next
.pointer:
  test rax, rax
  jz .next
  add rax, [rcx + r11 + TL_SCAN_AUX]
  mov rax, [rax]
  test rax, rax
  jnz .found
.next:
  inc r10
  jmp .loop
.found:
  mov rax, r10
  ret
.none:
  mov rax, -1
  ret

%ifdef TL_NEG_PUSH_NOLOCK
; TlPushCasNoLock(rdi: p, rsi: old, rdx: new) -> rax: the word found at p.
; TIMER_NEG=push_nolock, the push's negative control: CMPXCHG without the
; LOCK prefix. One instruction, so an interrupt on this core cannot split
; it: interrupts are taken on an instruction boundary
; (SDM §7.6). Without LOCK the read and the
; write are not one atomic operation for other cores, and it is not a
; barrier: only locked instructions order reads and writes
; (SDM §11.2.2). Pushes from two cores into
; one inbox can then overwrite each other; on one core it behaves as the
; locked push does.
global TlPushCasNoLock
TlPushCasNoLock:
  mov rax, rsi
  cmpxchg [rdi], rdx
  ret
%endif

; TlRevokeRecheck(rdi: flags, rsi: inbox) -> rax: the inbox word (0: the
; slot may be unlinked). TIMER.md 5.2 step 3, idle drop: revoked set (LOCK
; OR, the barrier), then the inbox re-read.
TlRevokeRecheck:
  lock or qword [rdi], TL_REVOKED
%ifdef TL_NEG_DROP_NO_RECHECK
  xor eax, eax
%else
  mov rax, [rsi]
%endif
  ret
