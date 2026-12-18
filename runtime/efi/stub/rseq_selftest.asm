; Kraken EFI stub, x86-64: the restartable sequences' test code
; (RSEQ_SELFTEST=1, build.sh; rseq_selftest_x64.cc). Microsoft convention
; for the routines the C++ calls (rcx, rdx, r8, r9 the arguments; rax, rcx,
; rdx, r8-r11 volatile; rbx, rsi, rdi, r12-r15 kept). Assembled only for
; the restartable sequences' test image.
;
; The block: 64 windows back to back, each exactly the x64 window shape the
; compiler's checker admits:
;   R: mov P, [W]
;   S: mov D, [B + 8]
;      mov Q, [W]
;      cmp P, Q
;      jne F
;   C: (outside the window: the check of D against P, counted)
;   F: (outside the window, after C) counted, then back to R.
; Then RseqIntRow's two windows (Y, X: Y first, so that Y's C lies inside
; the fast path's span [gRseqLo, gRseqHi) = [restart_0, commit_last) and
; RSEQ_NEG=commit_incl reaches the bisect there). gRseqTestTab is the table of all
; 67 (with RseqPassRow's, last) in the descriptor's form: Q, then Q entries of (start, commit,
; restart, fail, kind) as offsets from gRseqTestBlk; gRseqTestBlkEnd ends
; the text they lie in.
        bits    64
        default rel

RSEQ_TEST_WINDOWS equ 64
RSEQ_TEST_INT_VECTOR equ 0xE0  ; rseq_selftest_x64.h, kRseqTestIntVector
RSEQ_TEST_FB_ACT equ 936       ; Cpu::rseq_fb_act (entry.asm RSEQ_FB_ACT; the layout row checks gRseqTestFbActOff)

        section .text
        global RseqWinLoop
        global RseqWriteBurst
        global RseqIntRow
        global RseqPassRow
        global gRseqTestBlk
        global gRseqTestBlkEnd

; RseqWinLoop(rcx: W, rdx: B, r8: iterations, r9: counts) runs the block
; r8 times. counts (qwords): [0] commits with D = f(P) (P even), [1]
; fails (Q != P), [2] torn reads (P even, D != f(P)), [3] commits with P
; odd (a write in progress for the whole window: not checked). f(P) = ~P,
; as RseqWriteBurst writes it.
; gRseqTestBlk, the base of the table's offsets, is the routine's own
; address. Every label inside a routine is local (.name), so that no
; routine falls into a global label.
gRseqTestBlk:
RseqWinLoop:
  push rsi
  push rdi
  mov r10, rcx
  mov r11, rdx
.iter:
%macro RSEQ_TEST_WIN 1
.r%1:
  mov rax, [r10]
.s%1:
  mov rsi, [r11 + 8]
  mov rdi, [r10]
  cmp rax, rdi
  jne .f%1
.c%1:
  test al, 1
  jnz .o%1
  not rdi
  cmp rsi, rdi
  jne .t%1
  inc qword [r9]
  jmp .n%1
.t%1:
  inc qword [r9 + 16]
  jmp .n%1
.o%1:
  inc qword [r9 + 24]
  jmp .n%1
.f%1:
  inc qword [r9 + 8]
  jmp .r%1
.n%1:
%endmacro
%assign i 0
%rep RSEQ_TEST_WINDOWS
  RSEQ_TEST_WIN %[i]
%assign i i + 1
%endrep
  dec r8
  jnz .iter
  pop rdi
  pop rsi
  ret

; RseqIntRow(rcx: 0 or 1) -> rax: one window landed on by a software
; interrupt (INT RSEQ_TEST_INT_VECTOR, which the self-test's hook in
; InterruptStub ends without an EOI: an INT sets no in-service bit), with
; interrupts masked by the caller, so that nothing else lands. rcx counts
; the passes through S.
; 0, X: the INT's return rip is inside [S, C): each pass is rewound to R,
;   the third goes to F: rax = 3 (no rewind: 101, past C).
; 1, Y: the INT's return rip is C itself, outside the window: no rewind,
;   rax = 1 (a rewind at C, RSEQ_NEG=commit_incl: F, 103).
RseqIntRow:
  mov r8, rcx
  xor ecx, ecx
  test r8, r8
  jz .x_r
.y_r:
  nop
.y_s:
  inc rcx
  cmp rcx, 3
  jae .y_f
  int RSEQ_TEST_INT_VECTOR
.y_c:
  mov rax, rcx
  ret
.y_f:
  lea rax, [rcx + 100]
  ret
.x_r:
  nop
.x_s:
  inc rcx
  cmp rcx, 3
  jae .x_f
  int RSEQ_TEST_INT_VECTOR
  nop
.x_c:
  lea rax, [rcx + 100]
  ret
.x_f:
  mov rax, rcx
  ret

; RseqPassRow(rcx: N) -> rax: the passes through S, bit 63 set if the
; window reached C (else it went to F after N passes). The mechanism row
; of the fallback pass (rseq_selftest_x64.cc): while no pass is live on
; this CPU (Cpu::rseq_fb_act, RSEQ_TEST_FB_ACT) each pass through S takes
; INT RSEQ_TEST_INT_VECTOR inside [S, C), so the window is rewound K times
; in a row and a pass is due; in a live pass it runs on to C. The INT is
; followed by a jmp so that its return rip lies inside [S, C) (a return rip
; at C is not rewound); unrewound, the jmp still counts the pass and the
; row ends at F. Interrupts enabled (the pass's timer).
RseqPassRow:
  mov r8, rcx
  xor ecx, ecx
.z_r:
  nop
.z_s:
  inc rcx
  cmp qword [gs:RSEQ_TEST_FB_ACT], 0
  jne .z_c
  cmp rcx, r8
  jae .z_f
  int RSEQ_TEST_INT_VECTOR
  jmp .z_s                     ; the int's return rip, inside [S, C): rewound to R
.z_c:
  mov rax, rcx
  bts rax, 63
  ret
.z_f:
  mov rax, rcx
  ret
gRseqTestBlkEnd:

; RseqWriteBurst(rcx: W, rdx: B, r8: s, r9: n) -> s + n: n seqlock writes
; (W := 2s - 1, odd; the cell [B + 8] := ~(2s); W := 2s; then s + 1),
; plain MOVs, which TSO keeps in order for every other CPU's loads
; (SDM Vol. 3A 10.2.2: stores are not reordered with other stores).
RseqWriteBurst:
  mov rax, r8
.write:
  lea r10, [rax + rax - 1]
  mov [rcx], r10
  lea r11, [rax + rax]
  not r11
  mov [rdx + 8], r11
  lea r10, [rax + rax]
  mov [rcx], r10
  inc rax
  dec r9
  jnz .write
  ret

        section .rdata
        align 8
        global gRseqTestTab
gRseqTestTab:
  dq RSEQ_TEST_WINDOWS + 3
%assign i 0
%rep RSEQ_TEST_WINDOWS
  dq RseqWinLoop.s%[i] - gRseqTestBlk, RseqWinLoop.c%[i] - gRseqTestBlk, RseqWinLoop.r%[i] - gRseqTestBlk, RseqWinLoop.f%[i] - gRseqTestBlk, 0
%assign i i + 1
%endrep
  dq RseqIntRow.y_s - gRseqTestBlk, RseqIntRow.y_c - gRseqTestBlk, RseqIntRow.y_r - gRseqTestBlk, RseqIntRow.y_f - gRseqTestBlk, 0
  dq RseqIntRow.x_s - gRseqTestBlk, RseqIntRow.x_c - gRseqTestBlk, RseqIntRow.x_r - gRseqTestBlk, RseqIntRow.x_f - gRseqTestBlk, 0
  dq RseqPassRow.z_s - gRseqTestBlk, RseqPassRow.z_c - gRseqTestBlk, RseqPassRow.z_r - gRseqTestBlk, RseqPassRow.z_f - gRseqTestBlk, 0
        global gRseqTestFbActOff
gRseqTestFbActOff: dq RSEQ_TEST_FB_ACT
