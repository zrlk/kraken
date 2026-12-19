; Kraken EFI stub, x86-64: the domain kill's ordering instructions (DOMAINS,
; build.sh; domain_x64.cc, StampOne and DomKill). Assembled for every
; DOMAINS image. System V: arguments in rdi, rsi, rdx; the result in rax;
; only rax, rcx, rdx, rsi, rdi, r8-r11 changed. Except DomDoomedAsm,
; DomDoomedRunnableAsm, DomRecordAtAsm and DomDispatchAsm: Microsoft x64
; (below).
;
; A record's hdr is a naturally aligned quadword: an aligned quadword access
; is atomic (Intel SDM Vol. 3A (253668-090US) §11.1.1). Reads and
; writes are not reordered with locked instructions (SDM §11.2.2), and
; locked instructions have one total order (SDM §11.2.2). MFENCE: every load and
; store before it is globally visible before any load or store after it
; (SDM §11.2.5); reads do not pass an earlier MFENCE (SDM §11.2.2).
        bits    64
        default rel
        section .text
        global DomHdrLoad
        global DomStampCas
        global DomMfence
        global DomDoomedAsm
        global DomDoomedRunnableAsm
        global DomRecordAtAsm
        global DomDispatchAsm
        extern gDomFrames
        extern gDomFrameCount

%define TCB_HOME  448   ; SccTcb::home (runtime_x64.h static_assert)
%define TCB_FLAGS 472   ; SccTcb::kernel_spare2[kDomFlagsWord] (domain_x64.cc static_assert)
%define DOM_ALIVE 1     ; kDomAlive
%define IN_KILL   1     ; kDomInKill
%define FRAME_BYTES 0x200000          ; kFrameBytes (2 MiB)
%define PAGE_MASK   -4096             ; ~(kDomPageBytes - 1)
%define PG_MAGIC    0                 ; DomSlabPage::magic
%define PG_CREATOR  8                 ; DomSlabPage::creator
%define PG_SLOTS    16                ; DomSlabPage::slots
%define PAGE_MAGIC  0x3147415042534D44 ; kDomPageMagic, "DMSBPAG1"
%define DOM_LINK    4                 ; kDomLink
%define RUN_T          0              ; DomRun::t (thread_x64.cc)
%define RUN_DISPATCHES 8              ; DomRun::dispatches
%define DISPATCH_VICTIM   1           ; kDomDispatchVictim
%define DISPATCH_DEFERRED 2           ; kDomDispatchDeferred
; (domain_x64.cc and thread_x64.cc pin each of these with a static_assert.)

; DomHdrLoad(rdi: p) -> the quadword at p (one MOV load).
DomHdrLoad:
  mov rax, [rdi]
  ret

; DomStampCas(rdi: p, rsi: expected, rdx: now) -> 1 if the quadword at p
; was *expected and is now `now` (LOCK CMPXCHG), else 0 with *expected :=
; the quadword read. The store to *expected is the caller's own word.
DomStampCas:
  mov rax, [rsi]
  lock cmpxchg [rdi], rdx
  sete cl
  mov [rsi], rax
  movzx eax, cl
  ret

; DomMfence(): MFENCE.
DomMfence:
  mfence
  ret

; DomDoomedAsm and DomDoomedRunnableAsm take the Microsoft x64 convention
; (the C++ default of this target; domain_x64.cc declares them without
; KRAKEN_SCC_ABI), so their C++ wrappers are one JMP: t in rcx, the result
; in eax; only rax changed.
; DomDoomedAsm(rcx: t) -> 1 if t's HOME is not 0 and that record's hdr state
; byte is not ALIVE, else 0 (DomDoomed). Two MOV loads in program order: the
; HOME word, then the record's hdr (offset 0); the second depends on the first.
DomDoomedAsm:
  mov rax, [rcx + TCB_HOME]
  test rax, rax
  jz .no
  mov rax, [rax]
  cmp al, DOM_ALIVE
  je .no
  mov eax, 1
  ret
.no:
  xor eax, eax
  ret

; DomDoomedRunnableAsm(rcx: t) -> 1 if DomDoomedAsm(t) and t's kernel flags
; word has no IN_KILL, else 0 (DomDoomedRunnable; the dispatch re-check).
; Three MOV loads in program order: HOME, the record's hdr, the flags word.
DomDoomedRunnableAsm:
  mov rax, [rcx + TCB_HOME]
  test rax, rax
  jz .no
  mov rax, [rax]
  cmp al, DOM_ALIVE
  je .no
  mov rax, [rcx + TCB_FLAGS]
  test al, IN_KILL
  jnz .no
  mov eax, 1
  ret
.no:
  xor eax, eax
  ret

; DomRecordAtAsm(rcx: a, rdx: k, r8: refuse_link) -> a if a lies in a record
; frame, a's page is set up, slot k of it is in use and, when r8 != 0, the
; record's hdr state byte is not LINK; else 0 (domain_x64.cc RecordAt, which
; has already checked a's offset in its page and computed k < kDomSlots with
; no memory access). Microsoft x64, as DomDoomedAsm: only rax, r9-r11 changed.
; Its loads, each one MOV, in this program order: the frame count
; (gDomFrameCount), the frame bases gDomFrames[0..count) up to the first that
; holds a, the page's creator (NewPage stores it last: its publication), the
; page's magic, the page's slots word, then the record's hdr. x86 does not
; reorder loads with other loads (SDM §11.2.2), so the order is the writers'.
DomRecordAtAsm:
  mov r9d, [gDomFrameCount]
  lea r10, [gDomFrames]
  xor eax, eax
.scan:
  cmp rax, r9
  jae .no
  mov r11, [r10 + rax*8]
  neg r11
  add r11, rcx
  cmp r11, FRAME_BYTES
  jb .found
  inc rax
  jmp .scan
.found:
  mov r9, rcx
  and r9, PAGE_MASK
  mov r11, [r9 + PG_CREATOR]
  test r11, r11
  jz .no
  mov r11, [r9 + PG_MAGIC]
  mov r10, PAGE_MAGIC
  cmp r11, r10
  jne .no
  mov r11, [r9 + PG_SLOTS]
  bt r11, rdx
  jnc .no
  test r8, r8
  jz .yes
  mov r11, [rcx]
  cmp r11b, DOM_LINK
  je .no
.yes:
  mov rax, rcx
  ret
.no:
  xor eax, eax
  ret

; DomDispatchAsm(rcx: run, rdx: t, r8: defer_new, r9: defer_old) -> flags
; (thread_x64.cc DomDispatch; domain_x64.h). Microsoft x64: only rax, r10
; and r11 changed. In this program order: run->t := t by XCHG (implicitly
; locked: the publish, so the re-check's loads come after it,
; SDM §11.2.2); DomDoomedRunnableAsm's loads on t (HOME, hdr, flags; each one
; MOV); run->dispatches + 1 (one MOV load, one MOV store: only this CPU
; writes it); one MOV load each of *defer_new and *defer_old.
DomDispatchAsm:
  mov rax, rdx
  xchg [rcx + RUN_T], rax
  xor r10d, r10d
  mov rax, [rdx + TCB_HOME]
  test rax, rax
  jz .counted
  mov rax, [rax]
  cmp al, DOM_ALIVE
  je .counted
  mov rax, [rdx + TCB_FLAGS]
  test al, IN_KILL
  jnz .counted
  mov r10d, DISPATCH_VICTIM
.counted:
  mov rax, [rcx + RUN_DISPATCHES]
  inc rax
  mov [rcx + RUN_DISPATCHES], rax
  mov r11, [r8]
  mov rax, [r9]
  or rax, r11
  jz .done
  or r10d, DISPATCH_DEFERRED
.done:
  mov eax, r10d
  ret
