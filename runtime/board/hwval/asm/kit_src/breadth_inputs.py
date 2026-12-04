"""Register inputs of the breadth runs, generated from fixed seeds.

The target (breadth.py) and the home side (compare_breadth.py) both call
inputs(form, count, regs) and get the same list, so the inputs are never
stored: results carry only the md5 of the list (inputs_md5), which the home
side checks. Pure python >= 3.6, no dependencies; the generator is splitmix64
seeded from the sha256 of "hwval-breadth:<form>", so the values do not depend
on the python version.

Each register value is drawn from a mix: about half uniformly random 64-bit
values, the rest boundary values, small values (random bit width 0..16), sparse
values (AND of three random words), small negative values and single bits, so
that zero results, carries, sign changes and divide errors all occur.
"""
import hashlib

MASK = (1 << 64) - 1
EDGE = [0, 1, MASK, 1 << 63, (1 << 63) - 1, 0x80000000, 0x7FFFFFFF, 0xFFFFFFFF,
        0x100000000, 0x8000, 0x7FFF, 0xFFFF, 0x80, 0x7F, 0xFF, 2, 0xFFFFFFFF80000000,
        0xFFFFFFFFFFFF8000, 0xFFFFFFFFFFFFFF80, 0x5555555555555555, 0xAAAAAAAAAAAAAAAA,
        0x0123456789ABCDEF, 63, 64]
X64_REGS = ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp",
            "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
A64_REGS = ["x%d" % i for i in range(31)]


class SplitMix64(object):
    def __init__(self, seed):
        self.s = seed & MASK

    def next(self):
        self.s = (self.s + 0x9E3779B97F4A7C15) & MASK
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        return z ^ (z >> 31)


def value(g):
    k = g.next() % 16
    if k < 8:
        return g.next()
    if k < 10:
        return EDGE[g.next() % len(EDGE)]
    if k < 12:
        return g.next() & ((1 << (g.next() % 17)) - 1)
    if k < 13:
        return g.next() & g.next() & g.next()
    if k < 14:
        return (-(1 + (g.next() & 0xFFFF))) & MASK
    if k < 15:
        return 1 << (g.next() % 64)
    return (g.next() & 0xFF) * 0x0101010101010101


def inputs(form, count, regs):
    """count dicts {register: value}, for the form named form."""
    seed = int.from_bytes(hashlib.sha256(("hwval-breadth:" + form).encode()).digest()[:8], "little")
    g = SplitMix64(seed)
    return [dict((r, value(g)) for r in regs) for _ in range(count)]


def inputs_md5(lst, regs):
    h = hashlib.md5()
    for d in lst:
        h.update(",".join("%x" % d[r] for r in regs).encode() + b"\n")
    return h.hexdigest()


def x64_prelude(regs):
    """The movabsq input prelude, exactly as gen_kit.py writes it for the gate kit."""
    lines = ["# --- hwval input prelude (not part of the test) ---"]
    lines += ["movabsq $%#x, %%%s" % (regs[r], r) for r in X64_REGS]
    return "\n".join(lines) + "\n"


# Placeholder prelude values for the x86-64 template binary: each register's
# 8 immediate bytes are found in the linked binary and replaced per input.
def x64_sentinels():
    return dict((r, 0x5EEDC0DE00000000 | (0xA5 << 16) | (i + 1) << 8 | 0x3C)
                for i, r in enumerate(X64_REGS))
