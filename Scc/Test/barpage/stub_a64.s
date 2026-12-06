// The "BAR page" for the AArch64 run test (Scc/Test/BarPage.lean): scc_test_bar_map maps one
// fresh zero-filled read-write anonymous page of 4096 bytes and returns its address in x0
// (scc's first result register). It exits the process with status 102 if mmap fails.
// It changes only x0-x5 and x8.
	.text
	.globl scc_test_bar_map
	.type scc_test_bar_map, %function
	.p2align 2
scc_test_bar_map:
	mov x0, #0                  // addr = NULL
	mov x1, #4096               // length
	mov x2, #3                  // PROT_READ | PROT_WRITE
	mov x3, #0x22               // MAP_PRIVATE | MAP_ANONYMOUS
	mov x4, #-1                 // fd
	mov x5, #0                  // offset
	mov x8, #222                // mmap
	svc #0
	cmn x0, #4095
	b.hs 1f
	ret
1:	mov x0, #102
	mov x8, #94                 // exit_group
	svc #0
	b 1b
	.size scc_test_bar_map, .-scc_test_bar_map
