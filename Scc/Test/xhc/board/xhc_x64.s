	# The xHC test unit for the MSI line tests (runtime/efi/kmsi_test.sh):
	# hand-written and untrusted, for an x86-64 raw start of version 5 (one
	# window package, then its line). The frame (the routine trampolines,
	# scc_rt_main, the stack check, scc_rt_morestack, the routine table and
	# the GC tables) is scc's output for runtime/efi/park/park5_x64.s, with
	# the table widened to 24 slots and the device part (xhc_main and
	# xhc_handler, below scc_rt_morestack) added; scc_rt_main calls xhc_main
	# with the start block, and its result is the exit status. The GC tables
	# describe only scc's functions: nothing here allocates, and the image
	# runs no collector and no drive. All the xHCI knowledge is here, none in
	# the runtime. Assembled once per mode: --defsym XHC_MODE=0 (8 No Op
	# commands, each completion consumed), 1 (a storm: the handler never
	# consumes its event ring, so each ERDP write raises the interrupt
	# again), 2 (a storm the handler ends itself after 200 runs) or 3
	# (runtime/efi/fnpkg2_test.sh: a start of version 6, two window
	# packages; prints each function's vendor and device IDs and returns 0)
	# or 4 (the same start, both functions edu devices: binds a handler to
	# each function's line, has each raise one MSI and waits for both;
	# with --defsym EDU_NORAISE=1 it raises none, a negative control).
	.text
scc_text_start:
	.globl scc_kabi_start
scc_kabi_start:
	.type scc_rt_alloc, @function
scc_rt_alloc:
	jmp *scc_kabi_0(%rip)
	.size scc_rt_alloc, .-scc_rt_alloc
	.type scc_rt_alloc_tcb, @function
scc_rt_alloc_tcb:
	jmp *scc_kabi_1(%rip)
	.size scc_rt_alloc_tcb, .-scc_rt_alloc_tcb
	.type scc_rt_print, @function
scc_rt_print:
	jmp *scc_kabi_2(%rip)
	.size scc_rt_print, .-scc_rt_print
	.type scc_rt_park, @function
scc_rt_park:
	jmp *scc_kabi_3(%rip)
	.size scc_rt_park, .-scc_rt_park
	.type scc_rt_unpark, @function
scc_rt_unpark:
	jmp *scc_kabi_4(%rip)
	.size scc_rt_unpark, .-scc_rt_unpark
	.type scc_rt_abort, @function
scc_rt_abort:
	jmp *scc_kabi_5(%rip)
	.size scc_rt_abort, .-scc_rt_abort
	.type scc_rt_exit_thread, @function
scc_rt_exit_thread:
	jmp *scc_kabi_6(%rip)
	.size scc_rt_exit_thread, .-scc_rt_exit_thread
	.type scc_rt_exit_process, @function
scc_rt_exit_process:
	jmp *scc_kabi_7(%rip)
	.size scc_rt_exit_process, .-scc_rt_exit_process
	.type scc_rt_stack_take, @function
scc_rt_stack_take:
	jmp *scc_kabi_8(%rip)
	.size scc_rt_stack_take, .-scc_rt_stack_take
	.type scc_rt_stack_release, @function
scc_rt_stack_release:
	jmp *scc_kabi_9(%rip)
	.size scc_rt_stack_release, .-scc_rt_stack_release
	.type scc_rt_grow, @function
scc_rt_grow:
	jmp *scc_kabi_10(%rip)
	.size scc_rt_grow, .-scc_rt_grow
	.type scc_rt_thread_reserve, @function
scc_rt_thread_reserve:
	jmp *scc_kabi_11(%rip)
	.size scc_rt_thread_reserve, .-scc_rt_thread_reserve
	.type scc_rt_thread_init, @function
scc_rt_thread_init:
	jmp *scc_kabi_12(%rip)
	.size scc_rt_thread_init, .-scc_rt_thread_init
	.type scc_rt_spawn, @function
scc_rt_spawn:
	jmp *scc_kabi_13(%rip)
	.size scc_rt_spawn, .-scc_rt_spawn
	.type scc_rt_devmem_create, @function
scc_rt_devmem_create:
	jmp *scc_kabi_14(%rip)
	.size scc_rt_devmem_create, .-scc_rt_devmem_create
	.type scc_rt_devmem_map, @function
scc_rt_devmem_map:
	jmp *scc_kabi_15(%rip)
	.size scc_rt_devmem_map, .-scc_rt_devmem_map
	.type scc_rt_devmem_unmap, @function
scc_rt_devmem_unmap:
	jmp *scc_kabi_16(%rip)
	.size scc_rt_devmem_unmap, .-scc_rt_devmem_unmap
	.type scc_rt_rebind, @function
scc_rt_rebind:
	jmp *scc_kabi_17(%rip)
	.size scc_rt_rebind, .-scc_rt_rebind
	.type scc_rt_ln_try, @function
scc_rt_ln_try:
	jmp *scc_kabi_18(%rip)
	.size scc_rt_ln_try, .-scc_rt_ln_try
	.type scc_rt_ln_new, @function
scc_rt_ln_new:
	jmp *scc_kabi_19(%rip)
	.size scc_rt_ln_new, .-scc_rt_ln_new
	.type scc_rt_lend, @function
scc_rt_lend:
	jmp *scc_kabi_20(%rip)
	.size scc_rt_lend, .-scc_rt_lend
	.type scc_rt_lend_try, @function
scc_rt_lend_try:
	jmp *scc_kabi_21(%rip)
	.size scc_rt_lend_try, .-scc_rt_lend_try
	.type scc_rt_take_back, @function
scc_rt_take_back:
	jmp *scc_kabi_22(%rip)
	.size scc_rt_take_back, .-scc_rt_take_back
	.type scc_rt_devmap_o, @function
scc_rt_devmap_o:
	jmp *scc_kabi_23(%rip)
	.size scc_rt_devmap_o, .-scc_rt_devmap_o
	.globl scc_kabi_end
scc_kabi_end:

	.globl scc_rt_main
	.type scc_rt_main, @function
scc_rt_main:
	pushq %rbp
	movq %rsp, %rbp
.Lscc_rt_main.chk:
	leaq -16(%rsp), %rax
	movq %fs:8, %r11
	cmpq %r11, %rax
	jb .Lscc_rt_main.stk
	subq $16, %rsp
	movq %rdi, -8(%rbp)
.Lscc_rt_main.entry:
	movq %rsi, %rdi              # the start block (rsi at entry)
	call xhc_main
.Lscc_rt_main.x0:
	movq %rax, -16(%rbp)
	movq -16(%rbp), %rdi
	call scc_rt_exit_process
.Lscc_rt_main.x1:
	ud2
.Lscc_rt_main.stk:
	pushq %rdi
	pushq %rsi
	pushq %rdx
	pushq %rcx
	pushq %r8
	pushq %r9
	movl $16, %edi
	call scc_rt_morestack
.Lscc_rt_main.x2:
	popq %r9
	popq %r8
	popq %rcx
	popq %rdx
	popq %rsi
	popq %rdi
	jmp .Lscc_rt_main.chk
	.size scc_rt_main, .-scc_rt_main

	.globl wc_loop
	.type wc_loop, @function
wc_loop:
	pushq %rbp
	movq %rsp, %rbp
.Lwc_loop.chk:
	leaq -16(%rsp), %rax
	movq %fs:8, %r11
	cmpq %r11, %rax
	jb .Lwc_loop.stk
	subq $16, %rsp
	movq %rdi, -8(%rbp)
.Lwc_loop.entry:
	movq -8(%rbp), %rax
	movq $5, %rcx
	cmpq %rcx, %rax
	je .Lwc_loop.then0
	jmp .Lwc_loop.else1
.Lwc_loop.then0:
	movq $0, %rax
	movq %rbp, %rsp
	popq %rbp
.Lwc_loop.x0:
	ret
.Lwc_loop.else1:
	call scc_rt_park
.Lwc_loop.x1:
	movq -8(%rbp), %rax
	movq $1, %rcx
	addq %rcx, %rax
	jb .Lwc_loop.ovf
.Lwc_loop.x2:
	movq %rax, -16(%rbp)
	movq -16(%rbp), %rdi
	movq %rbp, %rsp
	popq %rbp
	jmp wc_loop
.Lwc_loop.ovf:
	movl $1, %edi
	call scc_rt_abort
	ud2
.Lwc_loop.stk:
	pushq %rdi
	pushq %rsi
	pushq %rdx
	pushq %rcx
	pushq %r8
	pushq %r9
	movl $16, %edi
	call scc_rt_morestack
.Lwc_loop.x3:
	popq %r9
	popq %r8
	popq %rcx
	popq %rdx
	popq %rsi
	popq %rdi
	jmp .Lwc_loop.chk
	.size wc_loop, .-wc_loop

	.globl wc_main
	.type wc_main, @function
wc_main:
	pushq %rbp
	movq %rsp, %rbp
.Lwc_main.chk:
	leaq -16(%rsp), %rax
	movq %fs:8, %r11
	cmpq %r11, %rax
	jb .Lwc_main.stk
	subq $16, %rsp
	movq %rdi, -8(%rbp)
.Lwc_main.entry:
	movq $0, %rdi
	movq %rbp, %rsp
	popq %rbp
	jmp wc_loop
.Lwc_main.stk:
	pushq %rdi
	pushq %rsi
	pushq %rdx
	pushq %rcx
	pushq %r8
	pushq %r9
	movl $16, %edi
	call scc_rt_morestack
.Lwc_main.x0:
	popq %r9
	popq %r8
	popq %rcx
	popq %rdx
	popq %rsi
	popq %rdi
	jmp .Lwc_main.chk
	.size wc_main, .-wc_main

	.type scc_rt_morestack, @function
scc_rt_morestack:
	pushq %rbp
	movq %rsp, %rbp
	movq %rdi, %rsi
	movq %rbp, %rdi
	call scc_rt_grow
	addq %rax, %rbp
	movq %rbp, %rsp
	movq %rdx, %rdi
	movq %rcx, %rsi
	call scc_rt_stack_release
	popq %rbp
.Lscc_rt_morestack.ret:
	ret
	.size scc_rt_morestack, .-scc_rt_morestack

	# ---------------------------------------------------------------- the xHC test unit
	# Hand-written, untrusted. Called by scc_rt_main with rdi = the start
	# block. Every kernel routine may change every register but rsp
	# (scc's ABI names no callee-saved register), so the state lives in
	# memory (xhc_v, xhc_st). The mode is xhc_mode (assembled with
	# --defsym XHC_MODE=0 noop, 1 storm, 2 report).
	.equ ST_BASE, 0
	.equ ST_IR0, 8
	.equ ST_ERVA, 16
	.equ ST_ERBUS, 24
	.equ ST_DEQ, 32
	.equ ST_CCS, 40
	.equ ST_RUNS, 48
	.equ ST_DONE, 56
	.equ ST_MODE, 64
	.equ ST_STOP, 72
	.equ V_BLK, 0
	.equ V_DEV, 8
	.equ V_SLOT, 16
	.equ V_LINE, 24
	.equ V_OP, 32
	.equ V_DB, 40
	.equ V_VA, 48
	.equ V_BUS, 56
	.equ V_CODE, 64
	.equ V_ENV, 72
	.equ V_MASKS, 80
	.equ V_ROUND, 88
	.equ V_LAST, 96
	.equ V_TRIES, 104
	.equ V_HEX, 112
	.equ NOOPS, 8
	.equ ROUNDS, 3
	.equ ER_TRBS, 64

.if XHC_MODE == 4
	.equ E0_RUNS, 0
	.equ E0_BASE, 8
	.equ E1_RUNS, 16
	.equ E1_BASE, 24
	.equ E0_PRE, 32
	.equ E1_PRE, 40
	.type edu_handler, @function
edu_handler:
	# Mode 4's handler (rdi = the function's run count, its BAR 0 base in
	# the next word), interrupts masked, on IST 1: counts the run and
	# clears the edu's interrupt status. Uses only rax and rsi.
	incq 0(%rdi)
	movq 8(%rdi), %rsi
	movl 0x24(%rsi), %eax
	movl %eax, 0x64(%rsi)
	ret
	.size edu_handler, .-edu_handler
.endif

	.type xhc_handler, @function
xhc_handler:
	# The line's handler (rdi = &xhc_st), interrupts masked, on IST 1.
	# Uses only rax, rcx, rdx, rsi, r8-r11 (LineEntry keeps every register).
	incq ST_RUNS(%rdi)
	movq ST_MODE(%rdi), %rax
	cmpq $1, %rax
	je .Lh_storm
	cmpq $2, %rax
	jne .Lh_consume
	movq ST_RUNS(%rdi), %rax
	cmpq ST_STOP(%rdi), %rax
	ja .Lh_consume
.Lh_storm:
	# Never consume: ERDP := the ring's start | EHB, behind the enqueue
	# index, so the xHC raises its interrupt again (IMAN.IP left pending).
	movq ST_IR0(%rdi), %rsi
	movq ST_ERBUS(%rdi), %rax
	movq %rax, %rdx
	shrq $32, %rdx
	movl %edx, 0x1c(%rsi)
	orl $8, %eax
	movl %eax, 0x18(%rsi)
	ret
.Lh_consume:
	movq ST_ERVA(%rdi), %r8
.Lh_next:
	movq ST_DEQ(%rdi), %rcx
	movq %rcx, %rdx
	shlq $4, %rdx
	movl 12(%r8,%rdx), %eax
	movl %eax, %r9d
	andl $1, %r9d
	cmpq ST_CCS(%rdi), %r9
	jne .Lh_ack
	shrl $10, %eax
	andl $63, %eax
	cmpl $33, %eax              # Command Completion Event
	jne .Lh_adv
	incq ST_DONE(%rdi)
.Lh_adv:
	incq %rcx
	cmpq $ER_TRBS, %rcx
	jb .Lh_store
	xorl %ecx, %ecx
	xorq $1, ST_CCS(%rdi)
.Lh_store:
	movq %rcx, ST_DEQ(%rdi)
	jmp .Lh_next
.Lh_ack:
	movq ST_IR0(%rdi), %rsi
	movl $3, 0(%rsi)            # IMAN: IP (write 1 to clear), IE kept
	movq ST_DEQ(%rdi), %rax
	shlq $4, %rax
	addq ST_ERBUS(%rdi), %rax
	movq %rax, %rdx
	shrq $32, %rdx
	movl %edx, 0x1c(%rsi)
	orl $8, %eax                # EHB: write 1 to clear
	movl %eax, 0x18(%rsi)
	ret
	.size xhc_handler, .-xhc_handler

	.type xhc_print, @function
xhc_print:
	# (rdi = text, rsi = length); rsp is 8 mod 16 on entry.
	subq $8, %rsp
	call scc_rt_print
	addq $8, %rsp
	ret
	.size xhc_print, .-xhc_print

	.type xhc_hex, @function
xhc_hex:
	# rdi = a value: printed as 16 hex digits and a newline.
	leaq xhc_buf(%rip), %rsi
	movl $16, %ecx
.Lx_dig:
	movq %rdi, %rax
	andl $15, %eax
	cmpl $10, %eax
	jb .Lx_num
	addl $39, %eax
.Lx_num:
	addl $48, %eax
	movb %al, -1(%rsi,%rcx)
	shrq $4, %rdi
	decl %ecx
	jnz .Lx_dig
	movb $10, 16(%rsi)
	movq %rsi, %rdi
	movl $17, %esi
	jmp xhc_print
	.size xhc_hex, .-xhc_hex

	.type xhc_wait_quiet, @function
xhc_wait_quiet:
	# Spins until the handler's run count stays the same over a spell
	# (the line masked, or the storm over); at most 400 spells.
	leaq xhc_v(%rip), %r8
	movq $400, V_TRIES(%r8)
.Lq_try:
	movq xhc_st+ST_RUNS(%rip), %rax
	movq %rax, V_LAST(%r8)
	movl $3000000, %ecx
.Lq_spin:
	pause
	decl %ecx
	jnz .Lq_spin
	movq xhc_st+ST_RUNS(%rip), %rax
	cmpq V_LAST(%r8), %rax
	je .Lq_done
	decq V_TRIES(%r8)
	jnz .Lq_try
.Lq_done:
	ret
	.size xhc_wait_quiet, .-xhc_wait_quiet

	.macro SAY label
	leaq \label(%rip), %rdi
	movl $(\label\()_end - \label), %esi
	call xhc_print
	.endm
	.macro SAYHEX label, value
	movq \value, %rax
	movq %rax, xhc_v+V_HEX(%rip)
	SAY \label
	movq xhc_v+V_HEX(%rip), %rdi
	call xhc_hex
	.endm
	.macro FAIL code
	movl $\code, %eax
	jmp .Lm_out
	.endm
	.macro REBIND code, env
	movq xhc_v+V_SLOT(%rip), %rdi
	movq xhc_v+V_LINE(%rip), %rsi
	movq \code, %rdx
	movq \env, %rcx
	call scc_rt_rebind
	.endm

	.type xhc_main, @function
xhc_main:
	pushq %rbp
	movq %rsp, %rbp
	subq $16, %rsp
	movq %rdi, xhc_v+V_BLK(%rip)
	movq xhc_mode(%rip), %rax
	movq %rax, xhc_st+ST_MODE(%rip)
	movq $200, xhc_st+ST_STOP(%rip)
	SAY m_start
.if XHC_MODE == 3 || XHC_MODE == 4
	# Modes 3 and 4: a start of version 6 (two window packages of 57 words, then
	# L and L (slot, line) pairs). Prints the first dword of each
	# function's configuration window (its vendor and device IDs) and
	# returns 0; touches no device register.
	movq xhc_v+V_BLK(%rip), %rsi
	movabsq $0x3154525453434353, %rax
	cmpq %rax, 0(%rsi)
	je 1f
	FAIL 10
1:	cmpq $6, 8(%rsi)
	je 1f
	FAIL 11
1:	movq 64+114*8(%rsi), %rax    # L: n_words = 2 * 57 + 1 + 2L
	leaq 115(%rax,%rax), %rax
	cmpq %rax, 16(%rsi)
	je 1f
	FAIL 12
1:	movq 64(%rsi), %rax         # the two device handles: non-zero, distinct
	testq %rax, %rax
	jz 2f
	cmpq 64+57*8(%rsi), %rax
	je 2f
	cmpq $0, 64+57*8(%rsi)
	jne 1f
2:	FAIL 30
1:	cmpq $4096, 64+56*8(%rsi)    # both configuration windows: 4096 bytes
	jne 2f
	cmpq $4096, 64+113*8(%rsi)
	je 1f
2:	FAIL 31
1:	movq 64+55*8(%rsi), %rax
	movl 0(%rax), %eax
	SAYHEX m_fn0, %rax
	movq xhc_v+V_BLK(%rip), %rsi
	movq 64+112*8(%rsi), %rax
	movl 0(%rax), %eax
	SAYHEX m_fn1, %rax
.if XHC_MODE == 4
	# Mode 4: both functions are edu devices (1234:11e8; BAR 0 register
	# 0x60 raises an interrupt, sent as an MSI when MSI is on; 0x24 reads
	# and 0x64 clears the status). One handler per line, then one raise
	# per function, then both lines unbound. A bind wakes its line once
	# (the handler runs on that wake too), so the run counts are taken
	# after a settling spell and before the raises, and each raise must
	# add a run.
	.ifndef EDU_NORAISE
	.set EDU_NORAISE, 0
	.endif
	movq xhc_v+V_BLK(%rip), %rsi
	cmpq $2, 64+114*8(%rsi)      # L >= 2: the two functions' lines first
	jae 1f
	FAIL 32
1:	movq 64+1*8(%rsi), %rax     # BAR 0 piece 0 of each package
	movq %rax, edu_st+E0_BASE(%rip)
	movq 64+58*8(%rsi), %rax
	movq %rax, edu_st+E1_BASE(%rip)
	cmpq $0x80, 64+2*8(%rsi)
	jb 2f
	cmpq $0x80, 64+59*8(%rsi)
	jae 1f
2:	FAIL 33
1:	movq 64+115*8(%rsi), %rdi   # line 0: slot, line word
	movq 64+116*8(%rsi), %rsi
	leaq edu_handler(%rip), %rdx
	leaq edu_st+E0_RUNS(%rip), %rcx
	call scc_rt_rebind
	SAYHEX m_bind, %rax
	movq xhc_v+V_BLK(%rip), %rsi
	movq 64+117*8(%rsi), %rdi   # line 1
	movq 64+118*8(%rsi), %rsi
	leaq edu_handler(%rip), %rdx
	leaq edu_st+E1_RUNS(%rip), %rcx
	call scc_rt_rebind
	SAYHEX m_bind, %rax
	movl $50000000, %ecx
1:	pause
	decl %ecx
	jnz 1b
	movq edu_st+E0_RUNS(%rip), %rax
	movq %rax, edu_st+E0_PRE(%rip)
	movq edu_st+E1_RUNS(%rip), %rax
	movq %rax, edu_st+E1_PRE(%rip)
	SAYHEX m_pre0, edu_st+E0_PRE(%rip)
	SAYHEX m_pre1, edu_st+E1_PRE(%rip)
	movq edu_st+E0_BASE(%rip), %rsi
.if EDU_NORAISE == 0
	movl $1, 0x60(%rsi)
.endif
	movl $200000000, %ecx
1:	movq edu_st+E0_RUNS(%rip), %rax
	cmpq edu_st+E0_PRE(%rip), %rax
	jne 2f
	pause
	decl %ecx
	jnz 1b
2:	movq edu_st+E1_BASE(%rip), %rsi
.if EDU_NORAISE == 0
	movl $1, 0x60(%rsi)
.endif
	movl $200000000, %ecx
1:	movq edu_st+E1_RUNS(%rip), %rax
	cmpq edu_st+E1_PRE(%rip), %rax
	jne 2f
	pause
	decl %ecx
	jnz 1b
2:	SAYHEX m_runs0, edu_st+E0_RUNS(%rip)
	SAYHEX m_runs1, edu_st+E1_RUNS(%rip)
	movq xhc_v+V_BLK(%rip), %rsi
	movq 64+115*8(%rsi), %rdi
	movq 64+116*8(%rsi), %rsi
	xorl %edx, %edx
	xorl %ecx, %ecx
	call scc_rt_rebind
	SAYHEX m_unbind, %rax
	movq xhc_v+V_BLK(%rip), %rsi
	movq 64+117*8(%rsi), %rdi
	movq 64+118*8(%rsi), %rsi
	xorl %edx, %edx
	xorl %ecx, %ecx
	call scc_rt_rebind
	SAYHEX m_unbind, %rax
	movq edu_st+E0_RUNS(%rip), %rax
	cmpq edu_st+E0_PRE(%rip), %rax
	jbe 1f
	movq edu_st+E1_RUNS(%rip), %rax
	cmpq edu_st+E1_PRE(%rip), %rax
	ja 2f
1:	FAIL 34
2:
.endif
	xorl %eax, %eax
	jmp .Lm_out
.endif
	# The block: version 5, 57 + 1 + 2L words, L >= 1.
	movq xhc_v+V_BLK(%rip), %rsi
	movabsq $0x3154525453434353, %rax
	cmpq %rax, 0(%rsi)
	je 1f
	FAIL 10
1:	cmpq $5, 8(%rsi)
	je 1f
	FAIL 11
1:	movq 64+57*8(%rsi), %rax    # L
	testq %rax, %rax
	jnz 1f
	FAIL 12
1:	movq 64(%rsi), %rax         # the device handle
	movq %rax, xhc_v+V_DEV(%rip)
	movq 64+58*8(%rsi), %rax    # the first line's slot and line word
	movq %rax, xhc_v+V_SLOT(%rip)
	movq 64+59*8(%rsi), %rax
	movq %rax, xhc_v+V_LINE(%rip)
	movq 64+8(%rsi), %rax       # BAR 0 piece 0: base, len, bar_off
	movq %rax, xhc_st+ST_BASE(%rip)
	cmpq $0x1000, 64+16(%rsi)
	jae 1f
	FAIL 13
1:	cmpq $0, 64+24(%rsi)
	je 1f
	FAIL 14
1:	# The registers: operational at CAPLENGTH, doorbells at DBOFF,
	# interrupter 0 at RTSOFF + 0x20 (xHCI 1.2, 5.3).
	movq xhc_st+ST_BASE(%rip), %rsi
	movzbl 0(%rsi), %eax
	addq %rsi, %rax
	movq %rax, xhc_v+V_OP(%rip)
	movl 0x14(%rsi), %eax
	andl $~3, %eax
	addq %rsi, %rax
	movq %rax, xhc_v+V_DB(%rip)
	movl 0x18(%rsi), %eax
	andl $~0x1f, %eax
	leaq 0x20(%rsi,%rax), %rax
	movq %rax, xhc_st+ST_IR0(%rip)
	# Halt (USBCMD.R/S := 0, wait for USBSTS.HCH), then reset (HCRST,
	# wait for it and for CNR to clear).
	movq xhc_v+V_OP(%rip), %rsi
	movl $0, 0(%rsi)
	movl $50000000, %ecx
1:	testl $1, 4(%rsi)
	jnz 2f
	pause
	decl %ecx
	jnz 1b
	FAIL 15
2:	movl $2, 0(%rsi)
	movl $50000000, %ecx
1:	testl $2, 0(%rsi)
	jnz 3f
	testl $0x800, 4(%rsi)
	jz 2f
3:	pause
	decl %ecx
	jnz 1b
	FAIL 16
2:	# One page of device memory: DCBAA at 0, ERST at 512, the command
	# ring at 1024, the event ring (64 TRBs) at 2048.
	movq xhc_v+V_DEV(%rip), %rdi
	movl $4096, %esi
	movl $4096, %edx
	call scc_rt_devmem_create
	testq %rax, %rax
	jnz 1f
	FAIL 17
1:	movq %rax, xhc_v+V_VA(%rip)
	movq %rax, %rdi
	xorl %eax, %eax
	movl $512, %ecx
	rep stosq
	movq xhc_v+V_DEV(%rip), %rdi
	movq xhc_v+V_VA(%rip), %rsi
	call scc_rt_devmem_map
	testq %rax, %rax
	jnz 1f
	FAIL 18
1:	movq %rax, xhc_v+V_BUS(%rip)
	movq xhc_v+V_VA(%rip), %rsi
	leaq 2048(%rsi), %rcx
	movq %rcx, xhc_st+ST_ERVA(%rip)
	leaq 2048(%rax), %rcx
	movq %rcx, xhc_st+ST_ERBUS(%rip)
	movq $0, xhc_st+ST_DEQ(%rip)
	movq $1, xhc_st+ST_CCS(%rip)
	movq %rcx, 512(%rsi)        # ERST entry 0: the segment, 64 TRBs
	movl $ER_TRBS, 520(%rsi)
	mfence
	movq xhc_v+V_OP(%rip), %rsi
	movl $1, 0x38(%rsi)         # CONFIG: MaxSlotsEn 1
	movq xhc_v+V_BUS(%rip), %rax
	movq %rax, %rdx
	shrq $32, %rdx
	movl %eax, 0x30(%rsi)       # DCBAAP
	movl %edx, 0x34(%rsi)
	addq $1024, %rax
	movq %rax, %rdx
	shrq $32, %rdx
	orl $1, %eax                # CRCR: RCS 1
	movl %eax, 0x18(%rsi)
	movl %edx, 0x1c(%rsi)
	movq xhc_st+ST_IR0(%rip), %rsi
	movl $1, 8(%rsi)            # ERSTSZ
	movq xhc_st+ST_ERBUS(%rip), %rax
	movq %rax, %rdx
	shrq $32, %rdx
	movl %eax, 0x18(%rsi)       # ERDP
	movl %edx, 0x1c(%rsi)
	movq xhc_v+V_BUS(%rip), %rax
	addq $512, %rax
	movq %rax, %rdx
	shrq $32, %rdx
	movl %eax, 0x10(%rsi)       # ERSTBA
	movl %edx, 0x14(%rsi)
	movl $0, 4(%rsi)            # IMOD 0
	movl $2, 0(%rsi)            # IMAN.IE
	# The handler bound, then the xHC run with interrupts on.
	leaq xhc_handler(%rip), %rax
	movq %rax, xhc_v+V_CODE(%rip)
	leaq xhc_st(%rip), %rax
	movq %rax, xhc_v+V_ENV(%rip)
	REBIND xhc_v+V_CODE(%rip), xhc_v+V_ENV(%rip)
	SAYHEX m_bind, %rax
	movq xhc_v+V_OP(%rip), %rsi
	movl $5, 0(%rsi)            # USBCMD: INTE, R/S
	movl $50000000, %ecx
1:	testl $1, 4(%rsi)
	jz 2f
	pause
	decl %ecx
	jnz 1b
	FAIL 19
2:	# No Op commands (TRB type 23, cycle 1): NOOPS in the noop mode, one
	# to start the storm otherwise; doorbell 0.
	movq xhc_v+V_VA(%rip), %rsi
	movl $NOOPS, %ecx
	cmpq $0, xhc_mode(%rip)
	je 1f
	movl $1, %ecx
1:	movl $((23 << 10) | 1), 1024+12(%rsi)
	addq $16, %rsi
	decl %ecx
	jnz 1b
	mfence
	movq xhc_v+V_DB(%rip), %rsi
	movl $0, 0(%rsi)
	cmpq $1, xhc_mode(%rip)
	je .Lm_storm
	cmpq $2, xhc_mode(%rip)
	je .Lm_report
	# noop: every completion seen by the handler.
	movl $200000000, %ecx
1:	cmpq $NOOPS, xhc_st+ST_DONE(%rip)
	jae 2f
	pause
	decl %ecx
	jnz 1b
2:	call xhc_wait_quiet
	SAYHEX m_done, xhc_st+ST_DONE(%rip)
	SAYHEX m_runs, xhc_st+ST_RUNS(%rip)
	cmpq $NOOPS, xhc_st+ST_DONE(%rip)
	je .Lm_unbind
	FAIL 20
.Lm_storm:
	# storm: each mask ends the runs; the closure rebind returned (bit 63
	# set) is passed back as it is, which re-arms the line.
	movq $0, xhc_v+V_MASKS(%rip)
	movq $0, xhc_v+V_ROUND(%rip)
1:	call xhc_wait_quiet
	SAYHEX m_runs, xhc_st+ST_RUNS(%rip)
	REBIND xhc_v+V_CODE(%rip), xhc_v+V_ENV(%rip)
	movq %rax, xhc_v+V_CODE(%rip)
	movq %rax, %rdi
	shrq $63, %rdi
	addq %rdi, xhc_v+V_MASKS(%rip)
	SAYHEX m_rearm, %rax
	incq xhc_v+V_ROUND(%rip)
	cmpq $ROUNDS, xhc_v+V_ROUND(%rip)
	jb 1b
	call xhc_wait_quiet
	SAYHEX m_runs, xhc_st+ST_RUNS(%rip)
	REBIND $0, $0
	movq %rax, %rdi
	shrq $63, %rdi
	addq %rdi, xhc_v+V_MASKS(%rip)
	SAYHEX m_unbind, %rax
	SAYHEX m_masks, xhc_v+V_MASKS(%rip)
	cmpq $ROUNDS+1, xhc_v+V_MASKS(%rip)
	je .Lm_ok
	FAIL 21
.Lm_report:
	# report: the handler ends the storm itself after ST_STOP runs.
	call xhc_wait_quiet
	SAYHEX m_runs, xhc_st+ST_RUNS(%rip)
.Lm_unbind:
	REBIND $0, $0
	SAYHEX m_unbind, %rax
	shrq $63, %rax
	jz .Lm_ok
	FAIL 22
.Lm_ok:
	xorl %eax, %eax
.Lm_out:
	movq %rax, xhc_v+V_TRIES(%rip)
	SAYHEX m_exit, xhc_v+V_TRIES(%rip)
	movq xhc_v+V_TRIES(%rip), %rax
	movq %rbp, %rsp
	popq %rbp
	ret
	.size xhc_main, .-xhc_main
	.org 0xfff8, 0
.Lgw0:
	.quad scc_gc_desc - .
scc_text_end:

	.section .text.scc_galign,"ax",@progbits
	.p2align 16
	.text
	.section .scc_kabi,"aw",@progbits
	.balign 4096
	.globl scc_kabi
scc_kabi:
	.quad 3551442629361353555
	.quad 24
scc_kabi_0:
	.quad 0
scc_kabi_1:
	.quad 0
scc_kabi_2:
	.quad 0
scc_kabi_3:
	.quad 0
scc_kabi_4:
	.quad 0
scc_kabi_5:
	.quad 0
scc_kabi_6:
	.quad 0
scc_kabi_7:
	.quad 0
scc_kabi_8:
	.quad 0
scc_kabi_9:
	.quad 0
scc_kabi_10:
	.quad 0
scc_kabi_11:
	.quad 0
scc_kabi_12:
	.quad 0
scc_kabi_13:
	.quad 0
scc_kabi_14:
	.quad 0
scc_kabi_15:
	.quad 0
scc_kabi_16:
	.quad 0
scc_kabi_17:
	.quad 0
scc_kabi_18:
	.quad 0
scc_kabi_19:
	.quad 0
scc_kabi_20:
	.quad 0
scc_kabi_21:
	.quad 0
scc_kabi_22:
	.quad 0
scc_kabi_23:
	.quad 0
	.balign 4096

	.data
	.balign 16
	.bss
	.balign 16
	.section .rodata
	.balign 8
scc_stackmap:
	.quad 6
	.quad .Lscc_rt_main.x0 - scc_text_start, 0, 0, 0
	.quad .Lscc_rt_main.x1 - scc_text_start, 0, 0, 0
	.quad .Lscc_rt_main.x2 - scc_text_start, 0, 1, 0
	.quad .Lwc_loop.x1 - scc_text_start, 0, 0, 1
	.quad .Lwc_loop.x3 - scc_text_start, 0, 0, 1
	.quad .Lwc_main.x0 - scc_text_start, 0, 1, 1
	.quad -8
	.quad -8


	.data
	.balign 64
xhc_st:
	.zero 128
xhc_v:
	.zero 128
xhc_buf:
	.zero 32
xhc_mode:
	.quad XHC_MODE
.if XHC_MODE == 4
	.balign 8
edu_st:
	.zero 48
.endif
	.section .rodata
m_start: .ascii "xhc: start\n"
m_start_end:
m_bind: .ascii "xhc: bind returned "
m_bind_end:
m_done: .ascii "xhc: completions "
m_done_end:
m_runs: .ascii "xhc: handler runs "
m_runs_end:
m_rearm: .ascii "xhc: rebind returned "
m_rearm_end:
m_unbind: .ascii "xhc: unbind returned "
m_unbind_end:
m_masks: .ascii "xhc: masks seen "
m_masks_end:
m_exit: .ascii "xhc: status "
m_exit_end:
.if XHC_MODE == 3 || XHC_MODE == 4
m_fn0: .ascii "xhc: fn0 id "
m_fn0_end:
m_fn1: .ascii "xhc: fn1 id "
m_fn1_end:
.endif
.if XHC_MODE == 4
m_runs0: .ascii "xhc: fn0 handler runs "
m_runs0_end:
m_runs1: .ascii "xhc: fn1 handler runs "
m_runs1_end:
m_pre0: .ascii "xhc: fn0 runs before the raise "
m_pre0_end:
m_pre1: .ascii "xhc: fn1 runs before the raise "
m_pre1_end:
.endif
	.section .note.GNU-stack,"",@progbits
	.section .rodata
	.balign 8
scc_gc_maps:
	.quad 2
	.quad 23
	.quad 7
	.quad scc_rt_main - scc_text_start
	.quad 256
	.quad 1
	.quad 0
	.quad 0
	.quad 0
	.quad .Lscc_rt_main.chk - scc_text_start
	.quad 0
	.quad 1
	.quad 1
	.quad 0
	.quad 0
	.quad .Lscc_rt_main.entry - scc_text_start
	.quad 0
	.quad 1
	.quad 2
	.quad 0
	.quad 0
	.quad .Lscc_rt_main.x0 - scc_text_start
	.quad 1
	.quad 0
	.quad 3
	.quad 0
	.quad 0
	.quad .Lscc_rt_main.x0 - scc_text_start
	.quad 0
	.quad 0
	.quad 3
	.quad 0
	.quad 0
	.quad .Lscc_rt_main.x1 - scc_text_start
	.quad 1
	.quad 0
	.quad 3
	.quad 0
	.quad 0
	.quad .Lscc_rt_main.x1 - scc_text_start
	.quad 0
	.quad 0
	.quad 3
	.quad 0
	.quad 0
	.quad .Lscc_rt_main.x2 - scc_text_start
	.quad 1
	.quad 1
	.quad 3
	.quad 0
	.quad 0
	.quad wc_loop - scc_text_start
	.quad 256
	.quad 0
	.quad 4
	.quad 0
	.quad 0
	.quad .Lwc_loop.chk - scc_text_start
	.quad 0
	.quad 0
	.quad 4
	.quad 0
	.quad 0
	.quad .Lwc_loop.entry - scc_text_start
	.quad 0
	.quad 0
	.quad 4
	.quad 0
	.quad 0
	.quad .Lwc_loop.then0 - scc_text_start
	.quad 0
	.quad 0
	.quad 4
	.quad 0
	.quad 0
	.quad .Lwc_loop.x0 - scc_text_start
	.quad 258
	.quad 0
	.quad 4
	.quad 0
	.quad 0
	.quad .Lwc_loop.else1 - scc_text_start
	.quad 0
	.quad 0
	.quad 4
	.quad 0
	.quad 0
	.quad .Lwc_loop.x1 - scc_text_start
	.quad 1
	.quad 0
	.quad 4
	.quad 0
	.quad 0
	.quad .Lwc_loop.x1 - scc_text_start
	.quad 0
	.quad 0
	.quad 4
	.quad 0
	.quad 0
	.quad .Lwc_loop.x2 - scc_text_start
	.quad 0
	.quad 0
	.quad 4
	.quad 0
	.quad 0
	.quad .Lwc_loop.x3 - scc_text_start
	.quad 1
	.quad 0
	.quad 4
	.quad 0
	.quad 0
	.quad wc_main - scc_text_start
	.quad 256
	.quad 1
	.quad 4
	.quad 0
	.quad 0
	.quad .Lwc_main.chk - scc_text_start
	.quad 0
	.quad 1
	.quad 5
	.quad 0
	.quad 0
	.quad .Lwc_main.entry - scc_text_start
	.quad 0
	.quad 0
	.quad 6
	.quad 0
	.quad 0
	.quad .Lwc_main.x0 - scc_text_start
	.quad 1
	.quad 1
	.quad 6
	.quad 0
	.quad 0
	.quad .Lscc_rt_morestack.ret - scc_text_start
	.quad 258
	.quad 0
	.quad 0
	.quad 0
	.quad 0
	.quad 28
	.quad 28
	.quad -30
	.quad -30
	.quad 28
	.quad 28
	.quad -30
scc_gc_succs:
	.quad 18
	.quad 21
	.quad scc_rt_main - scc_text_start
	.quad 1
	.quad 0
	.quad .Lscc_rt_main.chk - scc_text_start
	.quad 2
	.quad 1
	.quad .Lscc_rt_main.entry - scc_text_start
	.quad 1
	.quad 3
	.quad .Lscc_rt_main.x0 - scc_text_start
	.quad 1
	.quad 4
	.quad .Lscc_rt_main.x1 - scc_text_start
	.quad 0
	.quad 5
	.quad .Lscc_rt_main.x2 - scc_text_start
	.quad 1
	.quad 5
	.quad wc_loop - scc_text_start
	.quad 1
	.quad 6
	.quad .Lwc_loop.chk - scc_text_start
	.quad 2
	.quad 7
	.quad .Lwc_loop.entry - scc_text_start
	.quad 2
	.quad 9
	.quad .Lwc_loop.then0 - scc_text_start
	.quad 1
	.quad 11
	.quad .Lwc_loop.else1 - scc_text_start
	.quad 1
	.quad 12
	.quad .Lwc_loop.x1 - scc_text_start
	.quad 1
	.quad 13
	.quad .Lwc_loop.x2 - scc_text_start
	.quad 1
	.quad 14
	.quad .Lwc_loop.x3 - scc_text_start
	.quad 1
	.quad 15
	.quad wc_main - scc_text_start
	.quad 1
	.quad 16
	.quad .Lwc_main.chk - scc_text_start
	.quad 2
	.quad 17
	.quad .Lwc_main.entry - scc_text_start
	.quad 1
	.quad 19
	.quad .Lwc_main.x0 - scc_text_start
	.quad 1
	.quad 20
	.quad .Lscc_rt_main.chk - scc_text_start
	.quad .Lscc_rt_main.x2 - scc_text_start
	.quad .Lscc_rt_main.entry - scc_text_start
	.quad .Lscc_rt_main.x0 - scc_text_start
	.quad .Lscc_rt_main.x1 - scc_text_start
	.quad .Lscc_rt_main.chk - scc_text_start
	.quad .Lwc_loop.chk - scc_text_start
	.quad .Lwc_loop.x3 - scc_text_start
	.quad .Lwc_loop.entry - scc_text_start
	.quad .Lwc_loop.then0 - scc_text_start
	.quad .Lwc_loop.else1 - scc_text_start
	.quad .Lwc_loop.x0 - scc_text_start
	.quad .Lwc_loop.x1 - scc_text_start
	.quad .Lwc_loop.x2 - scc_text_start
	.quad wc_loop - scc_text_start
	.quad .Lwc_loop.chk - scc_text_start
	.quad .Lwc_main.chk - scc_text_start
	.quad .Lwc_main.x0 - scc_text_start
	.quad .Lwc_main.entry - scc_text_start
	.quad wc_loop - scc_text_start
	.quad .Lwc_main.chk - scc_text_start
scc_gc_rseq:
	.quad 0
scc_gc_desc:
	.quad 3554259586674541395
	.quad 2
	.quad scc_text_start - .
	.quad scc_text_end - .
	.quad scc_gc_maps - .
	.quad scc_gc_succs - .
	.quad scc_gc_rseq - .
	.quad scc_stackmap - .
	.quad scc_rt_morestack - .
	.quad .Lscc_rt_morestack.ret - .
