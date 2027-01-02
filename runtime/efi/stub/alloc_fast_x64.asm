; Kraken EFI stub: the allocation fast path SccRtAllocFast and its window table gAllocFastWin (NASM syntax).
;
; A trusted file (tools/runtime_trusted.txt), because the interrupt entries (entry.asm, RSEQ_REWIND and
; RSEQ_KWIN) send a thread interrupted at a rip in the window [.s, .c) to the exit .slow, and that is sound
; only while this routine keeps the window's shape:
;   - no store in [.r, .c) but the commit `mov [r8], rcx`, the window's last instruction (.c is one past it);
;   - no write to rdi, rsi, rdx or rsp in [.r, .c): SccRtAlloc reads them again at .slow;
;   - no call, push or pop in [.r, .c), and no branch out of it except to .slow;
;   - .slow is `jmp SccRtAlloc` (AllocSelfTestSlow in the self-test image), and gAllocFastWin is
;     {.r, .s, .c, .slow};
;   - [.r, .s) is only the load of this CPU's AllocBlock (Cpu.alloc_block at gs:30h), and a thread preempted
;     there resumes on the same CPU, so r8 still names that CPU's block. That holds because no thread moves
;     between CPUs: a thread's home CPU is set when it is spawned, and it is only ever run there. A commit that
;     lets a thread move must move that load into [.s, .c) or send [.r, .s) to its start.
; The compiler's inline allocation sequences are not this window: they load their block from SccTcb::alloc_blk
; (%fs:72), and the interrupt entries rewind them to their start through the window table the loader admits
; (rseq_load_x64.cc, its kind-1 entries).
; The routine's other claims (every other case reaches SccRtAlloc with rdi, rsi, rdx as they came, before
; anything is written; the registers it changes) are pinned with it. Test-only %ifdef arms inside it are
; pinned with it too (an edit to them trips the pin, by design).
;
; System V (a raw unit calls it through SccKabi slot 0); see runtime.asm for the conventions.
; Assembled with: nasm -f win64 (COFF for lld-link; see ../build.sh).

        bits    64
        default rel

%ifdef KRAKEN_RSEQ_ENTRIES
        extern gAllocInflight     ; runtime_x64.cc: the in-flight audit's count (RseqReport)
%endif
        section .text
        global SccRtAllocFast
        global SccRtAllocFastEnd
        extern SccRtAlloc
%ifdef KRAKEN_ALLOC_SELFTEST
        extern AllocSelfTestSlow  ; alloc_selftest_x64.cc
%endif
%ifdef KRAKEN_ALLOC_PLACE_COUNT
        extern gAllocPlace        ; runtime_x64.cc: objects, bytes placed, source units
%endif

; SccRtAllocFast(h: rdi, k: rsi, u: rdx) -> rax, System V: scc_rt_alloc
; (slot 0) with neither COLOURS nor DOMAINS, or with COLOURS=1 except in the test images that keep SccRtAlloc
; (GC_VERIFY, SCHED_DRIVE, ALLOC_SELFTEST; build.sh, runtime_x64.h, dom_alloc_x64.h). The same object as the
; C++ SccRtAlloc (runtime_x64.cc), in its usual case, with no call: k below
; 2^kHeaderLenBits, u below 2^59 (so 16u fits), bytes = (8 (1 + k (n + m))
; + 15) & ~15 at most 16u (u is the contract's check only), and bytes within
; this CPU's block (Cpu.alloc_block at gs:30h -> AllocBlock {cur, lim}; a CPU
; with no block yet has cur = lim = 0, so its first object goes to
; SccRtAlloc, which takes one); then cur bumped by bytes (lim is the end of
; the CPU's allowance, heap_budget_x64.h), the bytes zeroed, and the header
; h | k << kHeaderLenShift stored after the k m trace words; the result is
; the word after the header. The offsets and fields are pinned by
; static_asserts in runtime_x64.cc. There is no region test here: bytes within
; the block is at most kBlockBytes (2 MiB at most, BLOCK_KB), so an object
; with a region of 4 GiB or more always reaches SccRtAlloc's refusal.
; Every other case (bytes past the block's end included) jumps to SccRtAlloc
; with rdi, rsi, rdx as they came, BEFORE anything is written: SccRtAlloc
; then makes every test again, takes the next block or a run, and ends the
; unit as it does (UnitAbort, UnitFault). The block is this CPU's alone, as
; in SccRtAlloc: a plain load and store, no locked instruction (but
; ALLOC_PLACE_COUNT's report adds, a test build). Changes only
; rax, rcx, rdi, rsi, r8-r11 (caller-saved).
SccRtAllocFast:
%ifdef KRAKEN_ALLOC_FAST_NEG_SLOW
  jmp .slow                 ; ALLOC_FAST_NEG=slow (a test build): every object goes to SccRtAlloc
%endif
  cmp rsi, 10000000h        ; k >= 2^28 (kHeaderLenBits)
  jae .slow
  mov rax, rdx
  shr rax, 59               ; u >= 2^59
  jnz .slow
  mov r8, rdi
  shr r8, 8                 ; n: kHeaderNShift, 14 bits
  and r8d, 3FFFh
  mov r9, rdi
  shr r9, 22                ; m: kHeaderMShift, 14 bits
  and r9d, 3FFFh
  lea rax, [r8 + r9]
  imul rax, rsi             ; k (n + m) < 2^43: no overflow
  lea rax, [rax*8 + 8 + 15]
  and rax, -16              ; bytes
  mov rcx, rdx
  shl rcx, 4                ; 16u
  cmp rax, rcx              ; more than 16 bytes per source unit: SccRtAlloc's fault
  ja .slow
%ifdef KRAKEN_DOMAINS
  cmp rax, 10000h           ; kDomLargeBytes (dom_alloc_x64.h): check-and-add, no allowance
  jae .slow
%endif
  ; The window [.s, .c) (gAllocFastWin, below), with no interrupt mask: nothing here calls out, and
  ; its only store is the commit, its last instruction, so at every rip in [.r, .c) nothing is
  ; written and rdi, rsi and rdx are as the caller passed them. Every write of this CPU's lim
  ; (AllocLimSet, which keeps lim <= the domain allowance soft_end under DOMAINS) is made on this
  ; CPU by an interrupt handler (ClampFn, DropFn) or by masked or switch-path thread code, so one
  ; between .s and .c can only come through an interrupt entry, and an entry that finds the rip in
  ; [.s, .c) sends the thread to the exit (.slow), where SccRtAlloc makes every test again with
  ; interrupts masked (entry.asm, RSEQ_KWIN).
.r:                         ; SccRtAllocFast.r (gAllocFastWin[0])
  mov r8, [gs:30h]          ; this CPU's AllocBlock
.s:                         ; SccRtAllocFast.s: the window starts (gAllocFastWin[1])
  mov r10, [r8]             ; cur
  mov r11, [r8 + 8]         ; lim: min(the heap side's limit, the domain allowance) (AllocLimSet)
  sub r11, r10              ; room; borrow: cur past lim
  jb .slow
  cmp rax, r11              ; bytes past the limit: SccRtAlloc (the next block, a refill, or the heap abort)
  ja .slow
%ifdef KRAKEN_ALLOC_FAST_DOM_WIDE
  mov ecx, 4000             ; ALLOC_FAST_NEG=dom_wide (a test build): a wide window (Q-POS/Q-NEG)
.wide:
  pause
  dec ecx
  jnz .wide
%endif
  lea rcx, [r10 + rax]      ; cur bumped by bytes
  mov [r8], rcx             ; the commit: from here on no branch to .slow
.c:                         ; SccRtAllocFast.c: one past the commit (gAllocFastWin[2])
%ifdef KRAKEN_RSEQ_ENTRIES
  ; The in-flight audit (test images that test the window, KRAKEN_RSEQ_ENTRIES): the committed cur
  ; above lim as it is now. Every write of lim lowers it to at most cur or raises it (ClampFn,
  ; DropFn: lim := cur; a refill is not reached here), so only a bump decided on a lim that an
  ; interrupt lowered inside the window, i.e. one not sent to the exit, leaves cur > lim (RSEQ_NEG=
  ; no_kernel_window's evidence; want 0 otherwise). Counted in gAllocInflight (runtime_x64.cc).
  cmp rcx, [r8 + 8]
  jbe .inflight_ok
  lock inc qword [gAllocInflight]
.inflight_ok:
%endif
  mov r11, rax              ; bytes
%ifdef KRAKEN_ALLOC_PLACE_COUNT
  lock add qword [gAllocPlace], 1        ; ALLOC_PLACE_COUNT (a report build): the object,
  lock add qword [gAllocPlace + 8], r11  ; the bytes placed
  lock add qword [gAllocPlace + 16], rdx ; and its source units
%endif
  xor ecx, ecx
.zero:                      ; bytes is a nonzero multiple of 16
  mov qword [r10 + rcx], 0
  mov qword [r10 + rcx + 8], 0
  add rcx, 16
  cmp rcx, r11
  jb .zero
  imul r9, rsi              ; k m trace words
  shl r9, 3
  shl rsi, 36               ; k << kHeaderLenShift
  or rsi, rdi
  mov [r10 + r9], rsi
  lea rax, [r10 + r9 + 8]
%ifdef KRAKEN_COLOUR_ALLOC_FAST
  ; COLOURS=1: the colour at birth, as SccRtAlloc's KRAKEN_COLOUR_BIRTH:
  ; GoodColourOf(%fs:30h, the running thread's bad mask) = mask ? ~mask & kColourMask : 0. The
  ; thread is not switched here (a kernel-image rip on the kernel stack), so the mask is the one
  ; SccRtAlloc would read. r8, r9 and rcx are free after the header store.
  mov r8, [fs:30h]          ; SccTcb::bad_mask (runtime_x64.cc, static_assert at the end)
  mov rcx, r8
  not rcx
  mov r9, 700000000000h     ; kColourMask
  and rcx, r9
  test r8, r8
  cmovz rcx, r8             ; bad mask 0: no colour
  or rax, rcx
%ifdef KRAKEN_COLOUR_NEG3
  bts rax, 45               ; COLOUR_NEG=alloc_bad (a test build): colour 2 too, as KRAKEN_COLOUR_BIRTH_BAD
%endif
%endif
  ret
.slow:                      ; a branch out of the window, and its exit (gAllocFastWin[3])
%ifdef KRAKEN_ALLOC_SELFTEST
  jmp AllocSelfTestSlow     ; the self-test's record, then SccRtAlloc
%else
  jmp SccRtAlloc
%endif
SccRtAllocFastEnd:          ; one past SccRtAllocFast (HeapPreemptGuard, runtime_x64.cc)

; gAllocFastWin: SccRtAllocFast's window for the interrupt entries (entry.asm, RSEQ_REWIND and RSEQ_KWIN):
; .r, the window's start .s, one past its commit .c, and the exit an interrupted window leaves by (.slow).
; Read-only; its 32 bytes on one cache line.
  section .rodata
  align 32
  global gAllocFastWin
gAllocFastWin:
  dq SccRtAllocFast.r, SccRtAllocFast.s, SccRtAllocFast.c, SccRtAllocFast.slow
