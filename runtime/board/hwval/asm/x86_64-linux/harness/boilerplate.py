"""Verbatim copy of REGS, SAFE_YMMS, get_boilerplate from Kraken/X64/Test/asm_tests.py (md5 9c425a6e410eb9b065da590bebeb3709),
extracted by gen_kit.py. Do not edit: regenerate."""

REGS = ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp",
        "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]


SAFE_YMMS = [f"ymm{i}" for i in range(16)]


def get_boilerplate(instruction_text: str) -> str:
  reg_count = len(REGS)
  ymm_count = len(SAFE_YMMS)
  # We move all base registers + the eflags register into memory, so as to dump it later to stdout.
  # nb: we only read the YMM values since ZMMs are not widely supported
  total_bytes = (reg_count + 1) * 8 + ymm_count * 32
  ymm_base = (reg_count + 1) * 8

  moves = "\n    ".join([f"movq %{reg}, _final_state + {i*8}(%rip)" for i, reg in enumerate(REGS)])
  ymm_moves = "\n    ".join([f"vmovups %{ymm}, _final_state + {ymm_base + i * 32}(%rip)" for i, ymm in enumerate(SAFE_YMMS)])

  return f"""
.data
.align 8
_final_state: .space {total_bytes}
_old_rsp: .quad 0

.text
.globl _start
_start:
    # We start at an arbitrary 16B-aligned stack pointer. This makes it
    # difficult to match the value of PF in the simulator if any computation
    # is done using rsp (common for cleaning up the stack frame). Since PF
    # is computed only on the lower 8 bits, if we 256B-align rsp, we can
    # predict the value of PF (since we can choose rsp in the simulator).
    movq %rsp, _old_rsp(%rip)   # Save the old rsp.
    pushfq                      # We have to transfer rflags on the stack.
    popq %rax                   # Save rflags in rax.
    andq $-256, %rsp            # 256B-align rsp.
    pushq %rax                  # Prepare to restore rflags (after xorl stomps them).
    xorl %eax, %eax             # Zero rax (implicitly zero-extended dword op).
    popfq                       # Restore rflags + stack alignment.

# --- Test Code Start ---
{instruction_text}
# --- Test Code End ---
    movq _old_rsp(%rip), %rsp   # Restore the old stack pointer.
    {moves}
    {ymm_moves}
    pushfq
    popq %rax
    movq %rax, _final_state + {reg_count * 8}(%rip)

    # print syscall: arguments are 1 (syscall number), 1 (stdout), address of _final_state, and length of _final_state
    # See e.g. https://x64.syscall.sh/ for syscall table.
    movq $1, %rax
    movq $1, %rdi
    leaq _final_state(%rip), %rsi
    movq ${total_bytes}, %rdx
    syscall

    movq $60, %rax
    xorq %rdi, %rdi
    syscall
"""
