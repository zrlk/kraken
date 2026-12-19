; Kraken EFI stub, x86-64: the device-memory self-test's virtio send (IA
; item B; devmem_selftest_x64.cc Send and D2Send). Assembled only for the
; images that build devmem_selftest_x64 (DEVMEM_SELFTEST=1 or
; DEVMEM_TIMING=1, build.sh). System V: arguments in rdi, rsi, rdx, rcx,
; r8, r9; only rax, rcx, rdx, rsi, rdi, r8-r11 changed.
;
; The device reads the frame and the descriptor after it sees the avail
; index, and the index after the notify write. Every store the device reads
; is made here, in this order, so no part of that order rests on C++: C++
; prepares the frame in memory only the CPU reads (a staging buffer) and
; passes the values.
; - Writes are not reordered with other writes (Intel SDM Vol. 3A (253668-090US) §11.2.2),
;   so the frame, then the descriptor, then the ring
;   entry, then the index reach memory in program order.
; - MFENCE orders every earlier load and store before every later one
;   (SDM §11.2.2; Vol. 2B MFENCE), so the index is globally visible before
;   the notify store; the notify is an uncached MMIO store (virtio 4.1.5.2).
        bits    64
        default rel
        section .text
        global VirtqSubmit
        global LfenceRdtscLfence

; The submission (devmem_selftest_x64.cc, VirtqSubmitArgs), every field a
; naturally aligned quadword.
%define SUB_SRC 0      ; staging buffer (C++-private)
%define SUB_DST 8      ; the DMA buffer the descriptor names
%define SUB_BYTES 16   ; bytes to copy, a multiple of 8
%define SUB_DESC 24    ; descriptor 0 (2.7.5: addr 0, len 8, flags 12, next 14)
%define SUB_BUS 32     ; its addr (the DMA buffer's bus address)
%define SUB_RING 40    ; the avail ring entry (16-bit)
%define SUB_IDX 48     ; the avail index word (16-bit)
%define SUB_NEWIDX 56  ; the new index (low 16 bits)
%define SUB_NOTIFY 64  ; the queue's notify register (16-bit MMIO)
%define SUB_QUEUE 72   ; the queue number written to it (low 16 bits)

; VirtqSubmit(rdi: the submission): copies SUB_BYTES from SUB_SRC to
; SUB_DST (quadword MOVs), then writes descriptor 0 {SUB_BUS, SUB_BYTES, 0,
; 0}, the ring entry 0, the index SUB_NEWIDX, MFENCE, the notify SUB_QUEUE.
VirtqSubmit:
  mov rsi, [rdi + SUB_SRC]
  mov rdx, [rdi + SUB_DST]
  mov rcx, [rdi + SUB_BYTES]
  shr rcx, 3
  jz .desc
.copy:
  mov rax, [rsi]
  mov [rdx], rax
  add rsi, 8
  add rdx, 8
  dec rcx
  jnz .copy
.desc:
  mov rdx, [rdi + SUB_DESC]
  mov rax, [rdi + SUB_BUS]
  mov [rdx], rax
  mov rax, [rdi + SUB_BYTES]
  mov dword [rdx + 8], eax
  mov dword [rdx + 12], 0
  mov rdx, [rdi + SUB_RING]
  mov word [rdx], 0
  mov rdx, [rdi + SUB_IDX]
  mov rax, [rdi + SUB_NEWIDX]
  mov word [rdx], ax
  mfence
  mov rdx, [rdi + SUB_NOTIFY]
  mov rax, [rdi + SUB_QUEUE]
  mov word [rdx], ax
  ret

; LfenceRdtscLfence(): LFENCE, the TSC (RDTSC; edx:eax into rax), LFENCE, so
; the read starts after every earlier instruction has completed locally and
; no later instruction starts before it (Vol. 2B RDTSC: "If software requires
; RDTSC to be executed prior to execution of any subsequent instruction ...
; it can execute LFENCE immediately after RDTSC"). The timing rows' window
; brackets exactly the instructions between its two reads (IA item E). No
; ordering between CPUs.
LfenceRdtscLfence:
  lfence
  rdtsc
  lfence
  shl rdx, 32
  or rax, rdx
  ret
