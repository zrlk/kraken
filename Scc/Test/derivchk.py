#!/usr/bin/env python3
"""Check that no derived address is live at a safe point in scc's output (untrusted test).

The GC tables (scc_gc_maps) list, at every safe point (block entry, call return address, ret),
the registers and frame slots that hold a heap reference or a stack address. A value computed
from one of them by arithmetic (a derived address: `cellAddrs`' `sb`/`tb`, Scc/Lower/Term.lean;
an address computed from a stack address) is in no list, so a collector or the stack move would
leave it stale. Scc/LAYOUT.md section 4 promises that such values are never live at a safe
point; this script checks the promise on the assembler text, for x86-64 and AArch64.

Per function (its `.type f, @function` line to the next), over the text:

* Tags. The slots a function's map entries list with tag heap (resp. stack) are its heap
  (stack) slots; every IR register has one slot for the whole function in scc's output.
* Taint, forward (may, union at joins), per register and slot: a load from a heap slot gives
  `ref`, from a stack slot `stk`; a slot's address (`leaq d(%rbp)`, `add xd, sp, #k`) and
  the stack or frame pointer give `stk`; a register move copies the taint; any other
  instruction that writes a register taints it `hder` (resp. `sder`) if it reads a `ref` or
  `hder` (`stk` or `sder`) value; a store copies the register's taint to the slot; a load from
  any other memory and a call's results are clean. At a safe point the registers the map lists
  get their tag's taint.
* Sum words (Scc/Lower/Sum.lean, Scc/LAYOUT.md section 7: trace words are classified by
  value). With the constant operand `c` of an `and` or `add` known (a constant load into the
  register earlier in the same straight-line code): `and` with `0 <= c < 256` gives a clean
  value (a niche slot or arm index, below 256); `and` with `c = -8` (untagging) keeps the
  source's taint (an untagged reference is its base); `add` with `1 <= c <= 6` keeps `ref`
  (a reference tagged with its niche slot). A conditional select (`cmov`, `csel`) copies its
  operands' taints (their union), as a move does.
* Liveness, backward (strong: a store to a dead slot does not use its register): slots read
  and written by the text (and the slots a map lists, read at its safe point); registers read
  and written, calls reading the argument registers, `ret`
  and tail jumps the result or argument registers.

Reported, at each map key (a label scc_gc_maps names) of a function:

* DERIVED: a live register or slot with taint hder/sder. This is the bug the check is for. In
  maps version 2 a heap-derived location listed as a derived pair whose base is a heap root of
  the same entry is legal; a pair whose base is not one is
  reported as PAIR-BASE-MISSING (counted with DERIVED).
* UNTAGGED: a live slot not listed by the map, or a live register not listed, that may hold a
  `ref` or `stk` value. Not necessarily a bug (the analysis is a may-analysis), listed for review.

And per function with a grow stub (entry consistency, stale_roots()):

* STALE-ROOT: a register root of the stack-check entry that the stub's return entry does not
  list as the word the stub saved it to. A collection while the thread is in morestack does not
  trace it, the stub reloads it, and the stack check lists it as a root again.

* MISSING-STACK-PARAM: a tagged stack parameter live on entry (listed at the grow stub's
  return entry, at 16 + 8j from the frame record) that a stack-check entry does not list
  (missing_stack_params()).

Exit status: bit 0 (1) if any DERIVED, bit 1 (2) if any STALE-ROOT or MISSING-STACK-PARAM. Usage: derivchk.py ARCH FILE.s ...
(ARCH x64 or arm). Prints one summary line per file, then the findings.
"""
import re
import sys

X64_REGS = {}
for full, names in {
        'rax': ('rax', 'eax', 'ax', 'al'), 'rcx': ('rcx', 'ecx', 'cx', 'cl'),
        'rdx': ('rdx', 'edx', 'dx', 'dl'), 'rbx': ('rbx', 'ebx', 'bx', 'bl'),
        'rsi': ('rsi', 'esi', 'si', 'sil'), 'rdi': ('rdi', 'edi', 'di', 'dil'),
        'rbp': ('rbp', 'ebp', 'bp', 'bpl'), 'rsp': ('rsp', 'esp', 'sp', 'spl')}.items():
    for n in names:
        X64_REGS[n] = full
for i in range(8, 16):
    for suf in ('', 'd', 'w', 'b'):
        X64_REGS['r%d%s' % (i, suf)] = 'r%d' % i
X64_NUM = {'rax': 0, 'rcx': 1, 'rdx': 2, 'rbx': 3, 'rsp': 4, 'rbp': 5, 'rsi': 6, 'rdi': 7}
X64_NUM.update({'r%d' % i: i for i in range(8, 16)})

ARGS = {'x64': ['rdi', 'rsi', 'rdx', 'rcx', 'r8', 'r9'], 'arm': ['x%d' % i for i in range(8)]}
RESULTS = {'x64': ['rax', 'rdx', 'rcx', 'rsi', 'rdi', 'r8'], 'arm': ['x%d' % i for i in range(6)]}
CALLER_SAVED = {'x64': ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11'],
                'arm': ['x%d' % i for i in range(19)] + ['x30']}
SYSCALL_READS = {'x64': ['rax', 'rdi', 'rsi', 'rdx', 'r10', 'r8', 'r9'], 'arm': ['x8'] + ARGS['arm']}
FP = {'x64': 'rbp', 'arm': 'x29'}
SP = {'x64': 'rsp', 'arm': 'sp'}
REF, HDER, STK, SDER = 'ref', 'hder', 'stk', 'sder'


def split_args(s):
    """Operands separated by commas outside parentheses and brackets."""
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch in '([':
            depth += 1
        elif ch in ')]':
            depth -= 1
        if ch == ',' and depth == 0:
            out.append(cur.strip())
            cur = ''
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def known_consts(ins):
    """Per instruction, the registers holding a known constant before it: constant loads in
    straight-line code (forgotten at a label, a call and every other write of the register)."""
    out, cur = [], {}
    for pend, d in ins:
        if pend:
            cur = {}
        out.append(dict(cur))
        if d.flow in ('call', 'sys'):
            cur = {}
        if d.const is not None:
            r, v, part = d.const
            if part:
                sh, x = part
                if r in cur:
                    cur[r] = (cur[r] & ~(0xffff << sh) | (x << sh)) % 2 ** 64
            else:
                cur[r] = v
            for w in d.wregs - {r}:
                cur.pop(w, None)
        else:
            for w in d.wregs:
                cur.pop(w, None)
    return out


class Ins:
    """One decoded instruction: control flow, slot and register effects."""
    __slots__ = ('text', 'flow', 'target', 'load', 'store', 'rd_slots', 'wr_slots', 'taken',
                 'rregs', 'wregs', 'move', 'src', 'dst', 'stk_src', 'addr', 'memload',
                 'const', 'alu', 'select')

    def __init__(self, text):
        self.text = text
        self.flow = 'fall'
        self.target = None
        self.load = None      # (slot, dst reg): a full load of a slot into a register
        self.store = None     # (slot, src reg or None): a store of a register to a slot
        self.rd_slots = []
        self.wr_slots = []
        self.taken = []
        self.rregs = set()
        self.wregs = set()
        self.move = False     # a register-to-register copy src -> dst
        self.src = None
        self.dst = None
        self.stk_src = False  # writes a stack address (a slot's address, sp or fp)
        self.addr = set()     # registers read only as a memory operand's base or index
        self.memload = False  # a load from memory other than a slot: its result is clean
        self.const = None     # (reg, value, partial): a constant load (arm movk: partial)
        self.alu = None       # (op 'and'/'add', dst, src reg, constant operand reg)
        self.select = False   # a conditional select (cmov, csel): copies its operands' taints


def x64_reg(tok):
    return X64_REGS.get(tok[1:]) if tok.startswith('%') else None


X64_SLOT = re.compile(r'^(-?\d+)\(%rbp\)$')


def decode_x64(s):
    d = Ins(s)
    if s.startswith('lock '):
        s = s[5:].strip()
    op, _, rest = s.partition(' ')
    a = split_args(rest) if rest else []
    for i, x in enumerate(a):
        m = X64_SLOT.match(x)
        if not m:
            continue
        o = int(m.group(1))
        if o >= 0:
            continue  # frame record, incoming or tail-call argument words
        last = i == len(a) - 1
        if op.startswith('lea'):
            d.taken.append(o)
            d.stk_src = True
        elif op.startswith('mov') and last:
            src = x64_reg(a[0])
            if op == 'movq':
                d.wr_slots.append(o)
                d.store = (o, src)
            else:
                d.rd_slots.append(o)  # a narrower store keeps the rest of the word
                d.wr_slots.append(o)
                d.store = (o, None)
        elif op.startswith('mov') and i == 0:
            d.rd_slots.append(o)
            d.load = (o, x64_reg(a[-1]))
        else:
            d.rd_slots.append(o)
            if last and not op.startswith(('cmp', 'test')):
                d.wr_slots.append(o)
    if op == 'jmp':
        d.flow = 'jmp' if a and a[0].startswith('.L') else 'tail'
        d.target = a[0] if a else None
    elif op.startswith('j'):
        d.flow, d.target = 'jcc', a[0]
    elif op == 'call':
        d.flow, d.target = 'call', a[0]
    elif op in ('ret',):
        d.flow = 'ret'
    elif op in ('ud2', 'hlt'):
        d.flow = 'stop'
    elif op == 'syscall':
        d.flow = 'sys'
    for i, x in enumerate(a):
        for r in re.findall(r'%(\w+)', x):
            rr = X64_REGS.get(r)
            if rr is None:
                continue
            is_dst = i == len(a) - 1 and x.startswith('%')
            if is_dst and not op.startswith(('cmp', 'test', 'push', 'j', 'call')):
                d.wregs.add(rr)
            if not (is_dst and op.startswith(('mov', 'lea', 'pop', 'set'))):
                d.rregs.add(rr)
    if op.startswith(('xchg', 'xadd')):
        d.wregs |= set(r for r in (x64_reg(x) for x in a) if r)
    if op.startswith(('shl', 'shr', 'sar', 'rol', 'ror')) and len(a) == 2 and a[0] == '%cl':
        d.rregs.add('rcx')
    if op.startswith(('imul', 'mul', 'div', 'idiv')) and len(a) == 1:
        d.wregs |= {'rax', 'rdx'}
        d.rregs |= {'rax', 'rdx'}
    if op in ('cqo', 'cqto'):
        d.wregs.add('rdx')
        d.rregs.add('rax')
    if op.startswith('xor') and len(a) == 2 and a[0] == a[1] and x64_reg(a[0]):
        d.rregs.discard(x64_reg(a[0]))  # zeroing idiom: no read
    if op == 'movq' and len(a) == 2 and x64_reg(a[0]) and x64_reg(a[1]):
        d.move, d.src, d.dst = True, x64_reg(a[0]), x64_reg(a[1])
    if op.startswith('lea') and len(a) == 2 and re.search(r'\(%r[bs]p\)', a[0]) and not X64_SLOT.match(a[0]):
        d.stk_src = True
    if op.startswith('push'):
        d.wregs.add('rsp')
    if op.startswith('pop'):
        d.rregs.add('rsp')
    if not op.startswith('lea'):
        inmem, direct = set(), set()
        for x in a:
            if '(' in x:
                inmem |= set(X64_REGS[r] for r in re.findall(r'%(\w+)', x) if r in X64_REGS)
            elif x64_reg(x):
                direct.add(x64_reg(x))
        d.addr = inmem - direct
        if (op.startswith('mov') and len(a) == 2 and '(' in a[0] and x64_reg(a[1])
                and not X64_SLOT.match(a[0])):
            d.memload = True
    if op in ('movq', 'movabsq') and len(a) == 2 and a[0].startswith('$') and x64_reg(a[1]):
        try:
            d.const = (x64_reg(a[1]), int(a[0][1:], 0) % 2 ** 64, False)
        except ValueError:
            pass
    if op in ('andq', 'addq') and len(a) == 2 and x64_reg(a[0]) and x64_reg(a[1]):
        d.alu = (op[:3], x64_reg(a[1]), x64_reg(a[1]), x64_reg(a[0]))
    if op.startswith('cmov'):
        d.select = True
    return d


ARM_REG = re.compile(r'^([xw])(\d+)$')
ARM_MEM = re.compile(r'^\[(\w+)(?:,\s*#(-?\d+))?\]!?$')


def arm_reg(tok):
    m = ARM_REG.match(tok)
    if m:
        return 'x' + m.group(2)
    if tok in ('sp', 'x29', 'x30', 'fp', 'lr'):
        return {'fp': 'x29', 'lr': 'x30'}.get(tok, tok)
    return None


def decode_arm(s, fpoff):
    d = Ins(s)
    op, _, rest = s.partition(' ')
    a = split_args(rest) if rest else []
    for i, x in enumerate(a):
        m = ARM_MEM.match(x)
        if not (m and m.group(1) == 'sp'):
            continue
        o = int(m.group(2) or 0) - fpoff
        if o >= 0:
            continue
        if op in ('ldr', 'ldur'):
            d.rd_slots.append(o)
            d.load = (o, arm_reg(a[0]))
        elif op.startswith(('ldr', 'ldur')):
            d.rd_slots.append(o)
            d.load = (o, None)
        elif op in ('str', 'stur') and (a[0].startswith('x') or a[0] == 'xzr'):
            d.wr_slots.append(o)
            d.store = (o, arm_reg(a[0]))
        elif op.startswith(('str', 'stur')):
            d.rd_slots.append(o)
            d.wr_slots.append(o)
            d.store = (o, None)
        else:
            d.rd_slots.append(o)
    if op == 'add' and len(a) == 3 and a[1] == 'sp' and a[2].startswith('#') and a[0] not in ('sp', 'x29'):
        d.taken.append(int(a[2][1:]) - fpoff)
        d.stk_src = True
    if op == 'b':
        d.flow = 'jmp' if a[0].startswith('.L') else 'tail'
        d.target = a[0]
    elif op.startswith('b.') or op in ('cbz', 'cbnz', 'tbz', 'tbnz'):
        d.flow, d.target = 'jcc', a[-1]
    elif op in ('bl', 'blr'):
        d.flow, d.target = 'call', a[0]
    elif op == 'ret':
        d.flow = 'ret'
    elif op in ('br',):
        d.flow = 'tail'
    elif op in ('brk', 'udf', 'hlt'):
        d.flow = 'stop'
    elif op == 'svc':
        d.flow = 'sys'
    regs = [arm_reg(x) for x in a]
    nowrite = op.startswith(('str', 'stp', 'stur', 'cmp', 'cmn', 'tst', 'b.', 'cbz', 'cbnz', 'tbz', 'tbnz',
                             'dmb', 'dsb', 'isb', 'ret', 'svc', 'msr', 'prfm', 'stlr', 'stxr', 'stlxr')) \
        or op in ('b', 'bl', 'blr', 'br')
    if a and not nowrite and regs[0]:
        d.wregs.add(regs[0])
    if op.startswith(('ldp', 'ldxp', 'ldaxp')) and len(regs) > 1 and regs[1]:
        d.wregs.add(regs[1])
    if op.startswith(('stxr', 'stlxr', 'stxp', 'stlxp')) and regs and regs[0]:
        d.wregs.add(regs[0])
    if op.startswith(('swp', 'ldadd', 'cas')) and len(regs) > 1 and regs[1]:
        d.wregs.add(regs[1])
    for i, x in enumerate(a):
        for r in re.findall(r'\b([xw]\d+|sp)\b', x):
            rr = arm_reg(r)
            if rr is None:
                continue
            if i == 0 and not nowrite and x == r and not op.startswith(('movk', 'bfi', 'bfxil', 'csel')):
                continue  # destination only
            if op.startswith(('ldp', 'ldxp', 'ldaxp', 'swp', 'ldadd', 'cas')) and i == 1 and x == r:
                continue
            d.rregs.add(rr)
    if op == 'mov' and len(a) == 2 and arm_reg(a[0]) and arm_reg(a[1]):
        d.move, d.src, d.dst = True, arm_reg(a[1]), arm_reg(a[0])
        d.stk_src = d.src in ('sp', 'x29')
    if op in ('add', 'sub') and len(a) >= 2 and a[1] in ('sp', 'x29') and a[0] not in ('sp', 'x29'):
        d.stk_src = True
    inmem, direct = set(), set()
    for x in a:
        if x.startswith('['):
            inmem |= set(arm_reg(r) for r in re.findall(r'\b([xw]\d+|sp)\b', x))
        elif arm_reg(x):
            direct.add(arm_reg(x))
    d.addr = inmem - direct
    if op.startswith(('ld', 'swp', 'cas')) and any(x.startswith('[') for x in a) and d.load is None:
        d.memload = True
    if op in ('movz', 'movk', 'movn', 'mov') and len(a) >= 2 and arm_reg(a[0]) and a[1].startswith('#'):
        try:
            v = int(a[1][1:], 0)
            sh = int(a[2].split('#')[1]) if len(a) > 2 and 'lsl' in a[2] else 0
            if op == 'movn':
                v = ~(v << sh)
            d.const = (arm_reg(a[0]), (v << sh if op != 'movn' else v) % 2 ** 64,
                       (sh, v) if op == 'movk' else False)
        except (ValueError, IndexError):
            pass
    if op in ('and', 'add') and len(a) == 3 and all(arm_reg(x) for x in a):
        d.alu = (op, arm_reg(a[0]), arm_reg(a[1]), arm_reg(a[2]))
    if op == 'csel':
        d.select = True
    return d


class Fn:
    def __init__(self, name):
        self.name = name
        self.items = []  # ('L', label) or ('I', text)


def parse(path, arch):
    """The functions of a text and the scc_gc_maps entries: label -> (kind, roots)."""
    lines = open(path).read().split('\n')
    fns, cur = [], None
    for ln in lines:
        t = ln.strip()
        if t.startswith(('#', '//')):
            continue
        s = (t.split('//')[0] if arch == 'arm' else t.split('#')[0]).strip() if not t.startswith('.') else t
        if s.startswith('.type') and 'function' in s:
            cur = Fn(s.split()[1].rstrip(','))
            fns.append(cur)
            continue
        if cur is None:
            continue
        if s.startswith(('.section', '.data', '.bss', '.size')):
            cur = None
            continue
        if not s or s.startswith('.') and not s.endswith(':'):
            continue
        if s.endswith(':'):
            cur.items.append(('L', s[:-1]))
            continue
        cur.items.append(('I', s))
    words, on = [], False
    for ln in lines:
        s = ln.strip()
        if s == 'scc_gc_maps:':
            on = True
            continue
        if on:
            if s.endswith(':') or s.startswith('.section'):
                break
            if s.startswith('.quad'):
                words += [t.strip() for t in s[5:].split(',')]
    maps = {}
    for e in decode_maps(words)[1]:
        maps.setdefault(e.label, []).append(e)
    return fns, maps


class MapEntry:
    """One scc_gc_maps entry: its label, kind (0-2), frameless bit, the counts and first word as
    written, and its words split into roots, derived pairs (derived, base) and save words."""
    __slots__ = ('label', 'kind', 'frameless', 'first', 'n_roots', 'n_derived', 'n_saves',
                 'roots', 'pairs', 'saves')


def decode_maps(words):
    """(version, entries, R) of the scc_gc_maps words (as text tokens), format version 1 (5-word
    entries) or 2 (6-word entries; an entry's words are its roots, then its derived pairs, then its
    save words)."""
    if not words:
        return 0, [], 0
    version, n, r = int(words[0]), int(words[1]), int(words[2])
    ew = 6 if version == 2 else 5
    ws = [int(x) for x in words[3 + ew * n:3 + ew * n + r]]
    out = []
    for i in range(n):
        f = words[3 + ew * i:3 + ew * (i + 1)]
        e = MapEntry()
        e.label = f[0].split(' - ')[0].strip()
        e.kind, e.frameless = int(f[1]) & 0xff, bool(int(f[1]) & 256)
        e.n_roots, e.first, e.n_derived = int(f[2]), int(f[3]), int(f[4])
        e.n_saves = int(f[5]) if ew == 6 else 0
        a = e.first + e.n_roots
        e.roots = ws[e.first:a]
        e.pairs = [(ws[a + 2 * j], ws[a + 2 * j + 1]) for j in range(e.n_derived) if a + 2 * j + 1 < len(ws)]
        b = a + 2 * e.n_derived
        e.saves = ws[b:b + e.n_saves]
        out.append(e)
    return version, out, r


def root_locs(roots, arch):
    """Slots and registers of root words, by tag: {('slot', off) | ('reg', name): tag}."""
    out = {}
    for w in roots:
        t = w % 4
        tag = STK if t % 2 else REF
        if t >= 2:
            out[('slot', (w - t) // 4)] = tag
        else:
            n = w // 4
            if arch == 'x64':
                name = next((k for k, v in X64_NUM.items() if v == n), 'r?%d' % n)
            else:
                name = 'x%d' % n
            out[('reg', name)] = tag
    return out


def view(fn, arch):
    """Decoded instructions with their labels, and label -> index."""
    fpoff = 0
    if arch == 'arm':
        for k, it in fn.items:
            m = re.match(r'^add x29, sp, #(\d+)$', it) if k == 'I' else None
            if m:
                fpoff = int(m.group(1))
                break
    ins, lab, pend = [], {}, []
    shift = 0
    for j, (k, it) in enumerate(fn.items):
        if k == 'L':
            pend.append(it)
            lab[it] = len(ins)
            if arch == 'arm' and it.endswith('.stack_grow'):
                # The grow stub's frame: its slots are other words than the body's. It stores
                # the argument registers before it sets x29, so its offset comes from ahead.
                shift = STUB
                for k2, it2 in fn.items[j + 1:]:
                    m = re.match(r'^add x29, sp, #(\d+)$', it2) if k2 == 'I' else None
                    if m:
                        fpoff = int(m.group(1))
                        break
            continue
        d = decode_x64(it) if arch == 'x64' else decode_arm(it, fpoff + shift)
        ins.append((pend, d))
        pend = []
    # The x86-64 grow stub (from `.stk` on) runs before the frame is allocated, right after
    # `pushq %rbp; movq %rsp, %rbp`: its k-th `pushq` stores to frame slot -8k (the words the
    # stub's map names), and the `popq`s reload them.
    if arch == 'x64':
        stk = next((i for l, i in lab.items() if l.endswith('.stk')), None)
        depth = 0
        for k in range(stk if stk is not None else len(ins), len(ins)):
            d = ins[k][1]
            r = x64_reg(d.text.split()[-1]) if len(d.text.split()) == 2 else None
            if d.text.startswith('pushq ') and r:
                depth += 1
                d.store, d.wr_slots = (-8 * depth, r), [-8 * depth]
            elif d.text.startswith('popq ') and r and depth > 0:
                d.load, d.rd_slots = (-8 * depth, r), [-8 * depth]
                depth -= 1
    # The prologue's stack check: `leaq -N(%rsp), r` (`sub r, sp, #N`) is compared with the
    # stack limit and never used as an address; it is no stack address.
    for k in range(len(ins) - 1):
        d, nx = ins[k][1], ins[k + 1][1].text
        if arch == 'x64' and d.text.startswith('leaq') and '(%rsp)' in d.text and '%fs:' in nx:
            d.stk_src = False
            d.rregs.discard('rsp')
    return ins, lab


def succs(ins, lab):
    n, out = len(ins), []
    for k, (_, d) in enumerate(ins):
        nx = [k + 1] if k + 1 < n else []
        if d.flow in ('fall', 'call', 'sys'):
            out.append(nx)
        elif d.flow == 'jmp':
            out.append([lab[d.target]] if d.target in lab and lab[d.target] < n else [])
        elif d.flow == 'jcc':
            out.append(([lab[d.target]] if d.target in lab and lab[d.target] < n else []) + nx)
        else:
            out.append([])
    return out


STUB = 1 << 20  # offset of the AArch64 grow stub's slot names (view())
ARITY = {}  # function name -> its argument registers (arities()); others: all of them


def arities(fns, arch):
    """The argument registers of each function of a text: the ones its prologue stores to its
    frame slots, between the stack check's branch to the grow stub (`.stk` on x86-64,
    `.stack_grow` on AArch64) and the first label after it (scc copies every register parameter
    to its slot there). None when there is no such run."""
    out = {}
    for fn in fns:
        it = fn.items
        k = next((i for i, (t, x) in enumerate(it) if t == 'I' and x.startswith(('jb ', 'b.lo ', 'b.cc '))
                  and x.split()[-1].endswith(('.stk', '.stack_grow'))), None)
        if k is None:
            continue
        fpoff = 0
        for t, x in it[k + 1:]:
            m = re.match(r'^add x29, sp, #(\d+)$', x) if t == 'I' else None
            if m:
                fpoff = int(m.group(1))
                break
        regs = set()
        for t, x in it[k + 1:]:
            if t == 'L':
                break
            d = decode_x64(x) if arch == 'x64' else decode_arm(x, fpoff)
            if d.store is not None and d.store[1] in ARGS[arch]:
                regs.add(d.store[1])
            elif arch == 'arm' and x.startswith('stp '):
                regs |= set(r for r in (arm_reg(y) for y in split_args(x[4:])[:2]) if r in ARGS[arch])
        out[fn.name] = regs
    return out


# The runtime's and the kernel's routines: their number of argument words, as the repository
# states them (Scc/Lower/Runtime.lean's module comment; runtime/efi/stub/runtime_x64.h, enum of
# the routine table's slots, on the raw side; the prologues' grow stubs for scc_rt_morestack).
# scc_rt_spawn takes a variable number (child TCB, stack top, entry, arg, words...): all of them.
ROUTINE_ARITY = {
    'scc_rt_alloc': 3, 'scc_rt_alloc_tcb': 2, 'scc_rt_print': 2, 'scc_rt_park': 0,
    'scc_rt_unpark': 1, 'scc_rt_abort': 1, 'scc_rt_exit_thread': 0, 'scc_rt_exit_process': 1,
    'scc_rt_stack_take': 1, 'scc_rt_stack_release': 2, 'scc_rt_grow': 2,
    'scc_rt_thread_reserve': 0, 'scc_rt_thread_init': 1, 'scc_rt_morestack': 1,
    'scc_rt_devmem_create': 3, 'scc_rt_devmem_map': 2, 'scc_rt_devmem_unmap': 2,
}


def call_args(target, arch):
    t = (target or '').lstrip('*')
    if t in ROUTINE_ARITY:
        return set(ARGS[arch][:ROUTINE_ARITY[t]])
    return ARITY.get(t, set(ARGS[arch]))


def reads_writes(d, arch):
    """Registers read and written, with the calling convention's implicit ones."""
    rr, ww = set(d.rregs), set(d.wregs)
    if d.flow == 'call':
        rr |= call_args(d.target, arch)
        ww |= set(CALLER_SAVED[arch])
    elif d.flow == 'sys':
        rr |= set(SYSCALL_READS[arch])
        ww |= set(RESULTS[arch][:1]) | ({'rcx', 'r11'} if arch == 'x64' else set())
    elif d.flow == 'ret':
        rr |= set(RESULTS[arch])
    elif d.flow == 'tail':
        rr |= call_args(d.target, arch)
    return rr, ww


def is_epilogue(d, arch):
    """An instruction of the epilogue: it touches only sp, fp and the link register."""
    regs = (d.rregs | d.wregs) - {FP[arch], SP[arch], 'x30'}
    return not regs and not d.rd_slots and not d.wr_slots and d.flow == 'fall'


def ret_results(ins, k, arch):
    """The result registers a `ret` returns: scc moves the results into them right before the
    epilogue, so they are the registers that the run of moves and loads ending at the epilogue
    writes (more than the function's results when the run reaches further back: conservative)."""
    j = k - 1
    while j >= 0 and not ins[j + 1][0] and is_epilogue(ins[j][1], arch):
        j -= 1
    out = set()
    while j >= 0:
        d = ins[j][1]
        op = d.text.split(' ')[0]
        if d.flow != 'fall' or not d.wregs or not d.wregs <= set(RESULTS[arch]) \
                or not op.startswith(('mov', 'ldr', 'ldur')):
            break
        out |= d.wregs
        if ins[j][0]:
            break  # a label: another path may enter here
        j -= 1
    return out


def stale_roots(fn, ins, keys, listed, grow, arch):
    """Entry consistency of a grow stub: each register root of the stack-check entry (the
    function's symbol and its `.chk` / `.stack_check` label) must be listed, as the word the stub
    saves it to, at the stub's return entry (the call of scc_rt_morestack); else the stub reloads
    a value the collector did not trace there, and the stack check lists it again: STALE-ROOT."""
    chk = [k for k, ls in keys.items() if k < grow
           and any(l == fn.name or l.endswith(('.chk', '.stack_check')) for l in ls)]
    call = next((k for k in range(grow, len(ins)) if ins[k][1].flow == 'call'), None)
    if not chk or call is None or call + 1 not in keys:
        return []
    saved = {}
    for _, d in ins[grow:call]:
        if d.store is not None and d.store[1]:
            saved.setdefault(d.store[1], d.store[0])
    ret = listed[call + 1]
    out = []
    for k in sorted(chk):
        for (kind, r), tag in sorted(listed[k].items()):
            if kind != 'reg':
                continue
            o = saved.get(r)
            if o is None or ret.get(('slot', o)) != tag:
                where = 'unsaved' if o is None else 'stub slot %d' % (o + STUB if arch == 'arm' else o)
                out.append(('STALE-ROOT', fn.name, keys[k][0], r, '%s, %s' % (tag, where)))
    return out


def missing_stack_params(fn, ins, keys, maps, grow):
    """The tagged stack parameters live on entry (the slot roots at offsets 16 + 8j that the grow
    stub's return entry lists: the caller's outgoing words, relative to the frame record) that a
    stack-check entry does not list at the same offset with the same tag: MISSING-STACK-PARAM.
    A thread stopped at that entry has a live root no map names. At the framed x86-64 `.chk` the
    offset is from %rbp. At a frameless function-symbol entry (x86-64 `f`, AArch64 `.stack_check`)
    no frame record exists yet; the offset is read as from the frame record the prologue will
    build (x86-64 sp - 8, AArch64 sp - 16), the convention a fix would have to adopt: format 1
    has no slot roots at frameless entries."""
    chk = sorted(k for k, ls in keys.items() if k < grow
                 and any(l == fn.name or l.endswith(('.chk', '.stack_check')) for l in ls))
    call = next((k for k in range(grow, len(ins)) if ins[k][1].flow == 'call'), None)
    if not chk or call is None or call + 1 not in keys:
        return []

    def slots(k):
        out = {}
        for l in keys[k]:
            for e in maps[l]:
                for (kind, x), tag in root_locs(e.roots, ARCH[0]).items():
                    if kind == 'slot' and x >= 16:
                        out[x] = tag
        return out

    want = slots(call + 1)
    out = []
    for k in chk:
        have = slots(k)
        for o, tag in sorted(want.items()):
            if have.get(o) != tag:
                out.append(('MISSING-STACK-PARAM', fn.name, keys[k][0], 'word %d' % o,
                            '%s, stack param %d' % (tag, (o - 16) // 8)))
    return out


ARCH = ['x64']  # the architecture of the text being analysed (main())


def analyse(fn, maps, arch):
    """Findings (kind, function, label, location, taint) at the map keys of fn."""
    ins, lab = view(fn, arch)
    consts = known_consts(ins)
    n = len(ins)
    if n == 0:
        return []
    keys = {}
    for k, (ls, _) in enumerate(ins):
        for l in ls:
            if l in maps:
                keys.setdefault(k, []).append(l)
    for l in maps:
        if l == fn.name and 0 in lab.values():
            keys.setdefault(0, []).append(l)
    if not keys:
        return []
    # The stack-grow stub (from its label on) saves the argument registers: on AArch64 in a
    # frame of its own below the function's (view() names its slots apart), on x86-64 by
    # pushes into the words that are the body's first slots later, before the body has
    # written them. Either way a slot's tag in the body says nothing of the stub's word:
    # tags are kept per region, body (0) and stub (1).
    grow = min((i for l, i in lab.items() if l.endswith(('.stack_grow', '.stk'))), default=n)
    R = [0 if k < grow else 1 for k in range(n)]
    heap, stack = ({0: set(), 1: set()}, {0: set(), 1: set()})
    def locs_at(k, ws):
        out = {}
        for (kind, x), tag in root_locs(ws, arch).items():
            out[(kind, x - STUB if kind == 'slot' and R[k] and arch == 'arm' else x)] = tag
        return out

    listed, paired, badpair = {}, {}, []
    for k, ls in keys.items():
        locs, pk = {}, set()
        for l in ls:
            for e in maps[l]:
                locs.update(locs_at(k, e.roots))
                for dw, bw in e.pairs:
                    if dw % 2 or bw % 2 or bw not in e.roots:  # heap-tagged, base listed
                        badpair.append(('PAIR-BASE-MISSING', fn.name, l, str(dw), 'base %d' % bw))
                    else:
                        pk |= set(locs_at(k, [dw]))
        listed[k], paired[k] = locs, pk
        for (kind, x), tag in locs.items():
            if kind == 'slot':
                (heap if tag == REF else stack)[R[k]].add(x)
    stale = stale_roots(fn, ins, keys, listed, grow, arch) + missing_stack_params(fn, ins, keys, maps, grow)
    S = succs(ins, lab)
    preds = [[] for _ in range(n)]
    for k, ss in enumerate(S):
        for j in ss:
            preds[j].append(k)
    # liveness, backward
    rw = [reads_writes(d, arch) for _, d in ins]
    for k, (_, d) in enumerate(ins):
        if d.flow == 'ret':
            rr, ww = rw[k]
            rw[k] = ((rr - set(RESULTS[arch])) | ret_results(ins, k, arch), ww)
    live_in = [set() for _ in range(n)]
    changed = True
    while changed:
        changed = False
        for k in range(n - 1, -1, -1):
            d = ins[k][1]
            out = set()
            for j in S[k]:
                out |= live_in[j]
            rr, ww = rw[k]
            if d.store is not None and d.store[1] and ('s', d.store[0]) not in out:
                rr = rr - {d.store[1]}  # strong liveness: a store to a dead slot uses nothing
            new = (out - {('s', o) for o in d.wr_slots} - {('r', r) for r in ww}) \
                | {('s', o) for o in d.rd_slots} | {('r', r) for r in rr}
            if k in listed:
                new |= {('s', x) for (kind, x) in listed[k] if kind == 'slot'}
            if new != live_in[k]:
                live_in[k] = new
                changed = True
    # taint, forward
    tin = [None] * n
    tin[0] = {}
    work = [0]
    tout = [None] * n

    def enter(k, st):
        st = dict(st)
        for (kind, x), tag in listed.get(k, {}).items():
            if kind == 'reg':
                st[('r', x)] = frozenset([tag])
        return st

    def step(k, st):
        d = ins[k][1]
        st = dict(st)
        get = lambda key: st.get(key, frozenset())
        rr, ww = rw[k]
        if d.load is not None:
            o, r = d.load
            t = frozenset([REF]) if o in heap[R[k]] else frozenset([STK]) if o in stack[R[k]] else get(('s', o))
            for w in ww:
                st[('r', w)] = frozenset()
            if r:
                st[('r', r)] = t
            return st
        if d.store is not None:
            o, r = d.store
            st[('s', o)] = get(('r', r)) if r else frozenset()
            return st
        if d.move:
            st[('r', d.dst)] = get(('r', d.src)) | (frozenset([STK]) if d.src in (FP[arch], SP[arch]) else frozenset())
            return st
        if d.memload:
            for w in ww:
                if w not in (FP[arch], SP[arch]):
                    st[('r', w)] = frozenset()
            return st
        if d.select:
            t = frozenset()
            for r in rr - d.addr:
                t |= get(('r', r))
            for w in ww:
                if w not in (FP[arch], SP[arch]):
                    st[('r', w)] = t
            return st
        if d.alu is not None and d.alu[3] in consts[k]:
            op, dst, a0, cr = d.alu
            c = consts[k][cr]
            ta = get(('r', a0))
            t = None
            if op == 'and' and c < 256:
                t = frozenset()
            elif op == 'and' and c == 2 ** 64 - 8:
                t = frozenset(SDER if x == STK else x for x in ta)
            elif op == 'add' and 1 <= c <= 6 and ta <= {REF}:
                t = ta
            if t is not None:
                for w in ww:
                    if w not in (FP[arch], SP[arch]):
                        st[('r', w)] = t
                return st
        src = frozenset()
        for r in rr - d.addr:
            src |= get(('r', r))
        for o in d.rd_slots:
            src |= frozenset([REF]) if o in heap[R[k]] else frozenset([STK]) if o in stack[R[k]] else get(('s', o))
        t = set()
        if src & {REF, HDER}:
            t.add(HDER)
        if src & {STK, SDER} or d.stk_src:
            t.add(SDER if not d.taken else STK)
        if d.flow in ('call', 'sys'):
            t = set()
        for w in ww:
            if w not in (FP[arch], SP[arch]):
                st[('r', w)] = frozenset(t)
        for o in d.wr_slots:
            st[('s', o)] = frozenset(t)
        return st

    while work:
        k = work.pop()
        st = enter(k, tin[k])
        out = step(k, st)
        tout[k] = out
        for j in S[k]:
            if tin[j] is None:
                tin[j] = out
                work.append(j)
            else:
                merged = dict(tin[j])
                grew = False
                for key, v in out.items():
                    if not v <= merged.get(key, frozenset()):
                        merged[key] = merged.get(key, frozenset()) | v
                        grew = True
                if grew:
                    tin[j] = merged
                    work.append(j)
    found = list(stale) + badpair
    for k, ls in sorted(keys.items()):
        if tin[k] is None:
            continue
        st = enter(k, tin[k])
        lv = live_in[k]
        locs = listed[k]
        for key, t in st.items():
            if key not in lv or not t:
                continue
            loc = ('slot', key[1]) if key[0] == 's' else ('reg', key[1])
            if key[0] == 'r' and key[1] in (FP[arch], SP[arch], 'x30'):
                continue
            name = key[1] if key[0] == 'r' else ('slot %d' % key[1]) if key[1] > -STUB // 2 \
                else ('stub slot %d' % (key[1] + STUB))
            if t & {HDER, SDER} and not (loc in paired[k] and t <= {HDER, REF}):
                found.append(('DERIVED', fn.name, ls[0], name, ','.join(sorted(t))))
            elif t & {REF, STK} and loc not in locs:
                found.append(('UNTAGGED', fn.name, ls[0], name, ','.join(sorted(t))))
    return found


def main():
    arch = sys.argv[1]
    ARCH[0] = arch
    bad = stale = 0
    for path in sys.argv[2:]:
        fns, maps = parse(path, arch)
        ARITY.clear()
        ARITY.update(arities(fns, arch))
        found = []
        for fn in fns:
            found += analyse(fn, maps, arch)
        nd = sum(1 for f in found if f[0] in ('DERIVED', 'PAIR-BASE-MISSING'))
        ns = sum(1 for f in found if f[0] == 'STALE-ROOT')
        nm = sum(1 for f in found if f[0] == 'MISSING-STACK-PARAM')
        ns += nm
        print('%s: %d functions, %d map keys, DERIVED %d, STALE-ROOT %d, MISSING-STACK-PARAM %d, UNTAGGED %d'
              % (path, len(fns), len(maps), nd, ns - nm, nm, len(found) - nd - ns))
        for f in found:
            print('  %s %s %s %s (%s)' % f)
        bad += nd
        stale += ns
    return (1 if bad else 0) | (2 if stale else 0)


if __name__ == '__main__':
    sys.exit(main())
