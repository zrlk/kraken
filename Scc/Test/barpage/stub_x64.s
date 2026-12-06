# The "BAR page" for the x86-64 run test (Scc/Test/BarPage.lean): scc_test_bar_map maps one
# fresh zero-filled read-write anonymous page of 4096 bytes and returns its address in %rax
# (scc's first result register). It exits the process with status 102 if mmap fails.
# It changes only %rax and the registers the system call changes (%rcx, %r11) and the
# argument registers it sets.
	.text
	.globl scc_test_bar_map
	.type scc_test_bar_map, @function
scc_test_bar_map:
	xorl %edi, %edi             # addr = NULL
	movl $4096, %esi            # length
	movl $3, %edx               # PROT_READ | PROT_WRITE
	movl $0x22, %r10d           # MAP_PRIVATE | MAP_ANONYMOUS
	movq $-1, %r8               # fd
	xorl %r9d, %r9d             # offset
	movl $9, %eax               # mmap
	syscall
	cmpq $-4095, %rax
	jae 1f
	ret
1:	movl $102, %edi
	movl $231, %eax             # exit_group
	syscall
	ud2
	.size scc_test_bar_map, .-scc_test_bar_map
	.section .note.GNU-stack,"",@progbits
