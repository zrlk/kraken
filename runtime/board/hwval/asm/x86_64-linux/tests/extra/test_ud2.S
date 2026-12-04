# ud2 (scc emits it after calls that cannot return and in stubs): the CPU raises
# #UD, which Linux delivers as SIGILL. Kraken stops with "unimplemented". Native
# only in the kit (the gate harness would report the trap as a crash); the
# expected result is "both trapped".
movq $1, %rax
ud2
movq $2, %rax
