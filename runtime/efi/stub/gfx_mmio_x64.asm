; Kraken EFI stub, x86-64: the GFX read-out images' device accesses
; (gfx_mmio_x64.h; BOARD_GFX_READOUT=1, 2 or 3, build.sh). Each routine is
; one MOV; the read-outs reach configuration space, registers and memory
; only through these, so the order of the accesses is the order of the
; calls (opaque NASM objects, no LTO). System V (KRAKEN_SCC_ABI): arguments
; in rdi, rsi; the result in rax; nothing else is changed.
;
; Intel SDM Vol. 3A (sdm3a_090.txt):
; - The read-outs map what they read uncached (MapDeviceRegisters: UC).
;   UC: "All reads and writes appear on the system bus and are executed in
;   program order without reordering" (14.3, :27175-27176), and "The strong
;   uncached (UC) memory type forces a strong-ordering model on memory
;   accesses" (11.2.5, :18466). So the forcewake request (a store) reaches
;   the device before every later load, the acknowledge polls among them.
; - An aligned doubleword or quadword access is atomic (11.1.1, :17594,
;   :17597): each register or entry is read in one access.

        bits    64
        default rel
        section .text

        global GfxRoLoad32
        global GfxRoLoad64
        global GfxRoPut32

; GfxRoLoad32(rdi: p) -> the dword at p: one MOV load.
GfxRoLoad32:
  mov eax, [rdi]
  ret

; GfxRoLoad64(rdi: p) -> the quadword at p: one MOV load.
GfxRoLoad64:
  mov rax, [rdi]
  ret

; GfxRoPut32(rdi: p, esi: v): one MOV store (the forcewake page's request
; and release, its only stores).
GfxRoPut32:
  mov [rdi], esi
  ret
