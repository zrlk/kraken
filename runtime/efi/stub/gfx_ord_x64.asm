; Kraken EFI stub, x86-64: the page-flip test image's ordering-critical
; instructions (gfx_ord_x64.h; BOARD_GFX_FLIP=1, build.sh). Each routine is
; the instruction sequence its caller's ordering rests on; no C++ access
; stands for any of them. System V (KRAKEN_SCC_ABI): arguments in rdi, rsi,
; rdx; the result in rax; only rax, rcx, rdx and the argument registers are
; changed, all caller-saved.
;
; Where the runtime line has the same routine (ord_x64.asm MmioRead32 and
; MmioWrite32), the image uses that one and the copy here goes away; the
; image's README names the swap.
;
; The facts these routines rely on:
; - Intel SDM Vol. 3A (253668-090US) §11.1.1: an aligned doubleword or
;   quadword access is atomic, so a GGTT entry is one aligned 8-byte store.
; - UC: "All reads and writes appear on the system bus and are executed in
;   program order without reordering" (SDM §14.3). BAR pieces are
;   mapped UC, so register accesses issued in call order reach the device
;   in that order; posted writes are not passed by later posted writes or
;   reads on the path (PCI Express 6.0, Table 2-4).
; - "The WC memory type is weakly ordered by definition" (SDM §14.3.1);
;   SFENCE "Serializes all store (write) operations that occurred prior to
;   the SFENCE instruction" (SDM §11.2.5): a fill through the aperture
;   is complete before any later store, such as the plane's surface
;   address.
; - "No write to memory may be reordered with an execution of the CLFLUSH
;   instruction" (SDM §11.2.2): a page filled and flushed is in memory.
; - "MFENCE instructions cannot pass earlier reads, writes, or executions
;   of CLFLUSH and CLFLUSHOPT" and "Reads cannot pass earlier LFENCE and
;   MFENCE instructions" (both SDM §11.2.2): a load after CLFLUSH; MFENCE
;   misses the cache and reads memory.

        bits    64
        default rel
        section .text

        global GfxMmioRead32
        global GfxMmioWrite32
        global GfxMmioWrite64
        global GfxWcFillSfence
        global GfxFillFlushPage
        global GfxFlushRead32

; GfxMmioRead32(rdi: p) -> the dword at p: one MOV load.
GfxMmioRead32:
  mov eax, [rdi]
  ret

; GfxMmioWrite32(rdi: p, esi: v): one MOV store.
GfxMmioWrite32:
  mov [rdi], esi
  ret

; GfxMmioWrite64(rdi: p, rsi: v): one aligned 8-byte MOV store (a GGTT
; entry: the GPU never sees half of it).
GfxMmioWrite64:
  mov [rdi], rsi
  ret

; GfxWcFillSfence(rdi: dst, rsi: pattern, rdx: count of 8-byte words, at
; least 1): count MOV stores of the pattern, then SFENCE.
GfxWcFillSfence:
.word:
  mov [rdi], rsi
  add rdi, 8
  dec rdx
  jnz .word
  sfence
  ret

%ifdef KRAKEN_GFX_GUC
        global GfxWcCopySfence

; GfxWcCopySfence(rdi: dst, rsi: src, rdx: count of 8-byte words, at least
; 1): count 8-byte MOV loads from src, each followed by a MOV store to dst,
; ascending; then SFENCE (the GuC test image, BOARD_GFX_GUC=1: the blob,
; ADS, context image, ring and batches are copied through a WC mapping and
; must be complete before the register write that hands them to the GuC or
; an engine; SDM sections 11.2.5 and 14.3 as above). Only the GB5_TEST=2 mutant
; leaves the SFENCE out.
GfxWcCopySfence:
.word:
  mov rax, [rsi]
  mov [rdi], rax
  add rsi, 8
  add rdi, 8
  dec rdx
  jnz .word
%ifndef KRAKEN_GB5_NO_SFENCE
  sfence
%endif
  ret
%endif

; GfxFillFlushPage(rdi: page, 4096-aligned; rsi: pattern): each 64-byte
; line gets eight MOV stores of the pattern, then CLFLUSH of that line.
GfxFillFlushPage:
  lea rax, [rdi + 4096]
.line:
  mov [rdi], rsi
  mov [rdi + 8], rsi
  mov [rdi + 16], rsi
  mov [rdi + 24], rsi
  mov [rdi + 32], rsi
  mov [rdi + 40], rsi
  mov [rdi + 48], rsi
  mov [rdi + 56], rsi
  clflush [rdi]
  add rdi, 64
  cmp rdi, rax
  jb .line
  ret

; GfxFlushRead32(rdi: p) -> the dword at p as memory holds it: CLFLUSH of
; its line, MFENCE, then one MOV load.
GfxFlushRead32:
  clflush [rdi]
  mfence
  mov eax, [rdi]
  ret
