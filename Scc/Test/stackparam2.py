#!/usr/bin/env python3
"""Tagged stack parameters at the function symbol, independent of the grow stub (untrusted test).

derivchk.py's MISSING-STACK-PARAM rule finds the tagged stack parameters from the grow stub's
return entry. This check finds them without the stub, so it also covers a function without one:
from the prologue's copies of incoming words before the first body label (x64
`movq K(%rbp),%r; movq %r,S(%rbp)`, AArch64 `ldr xN,[sp,#K]; str xN,[sp,#S]` with K - fpoff >= 16),
and in register-allocated code (the back end, L4 and up) from a direct load of word K into a
register that the first body label's map lists. A copy is tagged if slot S (or the register) is
a root at any entry of the function before its stubs. It reports each function whose entry map
(at its symbol's address) does not list word K with that tag.

A dead stack parameter (never listed anywhere) shows no tag in the text; those count as untagged
copies, and only an IR-side check (Scc/Test/ParamRootsTest.lean) sees them.

Usage: stackparam2.py x64|arm FILE.s...  Exit status 1 if any function is reported.
"""
import os, re, sys

# derivchk's parser (parse, root_locs), without its command line
_dc = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'derivchk.py')
exec(open(_dc).read().replace("if __name__ == '__main__':", "if False:"))
arch = sys.argv[1]
tot = {'fn': 0, 'stub': 0, 'nostub': 0, 'inst': 0}
names = set(); nostub_names = set(); untagged_copies = 0
for path in sys.argv[2:]:
    fns, maps = parse(path, arch)
    for fn in fns:
        it = fn.items
        labs = [fn.name]
        for t, x in it:
            if t == 'L':
                if x.endswith(('.stack_grow', '.stk')): break  # stub entries name stub-frame words
                labs.append(x)
        has_stub = any(t == 'I' and x.startswith(('jb ', 'b.lo ')) for t, x in it)
        fpoff = 0
        if arch == 'arm':
            for t, x in it:
                m = re.match(r'^add x29, sp, #(\d+)$', x) if t == 'I' else None
                if m: fpoff = int(m.group(1)); break
        # prologue: instructions up to the first label other than the stack-check label
        pro = []
        for t, x in it:
            if t == 'L':
                if x == fn.name or x.endswith(('.chk', '.stack_check')): continue
                break
            pro.append(x)
        copies = []
        for a, b in zip(pro, pro[1:]):
            if arch == 'x64':
                m1 = re.match(r'^movq (\d+)\(%rbp\), %(\w+)$', a); m2 = re.match(r'^movq %(\w+), (-\d+)\(%rbp\)$', b)
                if m1 and m2 and m1.group(2) == m2.group(1) and int(m1.group(1)) >= 16:
                    copies.append((int(m1.group(1)), int(m2.group(2))))
            else:
                m1 = re.match(r'^ldr (x\d+), \[sp, #(\d+)\]$', a); m2 = re.match(r'^str (x\d+), \[sp, #(\d+)\]$', b)
                if m1 and m2 and m1.group(1) == m2.group(1) and int(m1.group(2)) - fpoff >= 16:
                    copies.append((int(m1.group(2)) - fpoff, int(m2.group(2)) - fpoff))
        # register-allocated code (be L4+): incoming word loaded straight into a register, tagged by
        # the first body label's map; recorded as slot name ('r', reg)
        body0 = next((x for t, x in it if t == 'L' and x != fn.name and not x.endswith(('.chk', '.stack_check'))), None)
        regtag = {}
        if body0:
            for e in maps.get(body0, []):
                for (kind, x), tag in root_locs(e.roots, arch).items():
                    if kind == 'reg': regtag[x] = tag
        incop = {c[0] for c in copies}
        for a in pro:
            if arch == 'x64':
                m1 = re.match(r'^movq (\d+)\(%rbp\), %(\w+)$', a)
                if m1 and int(m1.group(1)) >= 16 and int(m1.group(1)) not in incop and m1.group(2) in regtag:
                    copies.append((int(m1.group(1)), ('r', m1.group(2))))
            else:
                m1 = re.match(r'^ldr (x\d+), \[sp, #(\d+)\]$', a)
                if m1 and int(m1.group(2)) - fpoff >= 16 and int(m1.group(2)) - fpoff not in incop and m1.group(1) in regtag:
                    copies.append((int(m1.group(2)) - fpoff, ('r', m1.group(1))))
        if not copies: continue
        slot_tag = {}
        for l in labs:
            for e in maps.get(l, []):
                for (kind, x), tag in root_locs(e.roots, arch).items():
                    if kind == 'slot': slot_tag.setdefault(x, tag)
        # the entry's map: keyed at the symbol or at another label at its address (AArch64:
        # the stack check label, the last label there)
        entry_labs = []
        for t, x in it:
            if t != 'L': break
            entry_labs.append(x)
        sym = {}
        for e in [e for l in [fn.name] + entry_labs for e in maps.get(l, [])]:
            for (kind, x), tag in root_locs(e.roots, arch).items():
                if kind == 'slot': sym[x] = tag
        miss = []
        for inc, s in copies:
            tag = regtag.get(s[1]) if isinstance(s, tuple) else slot_tag.get(s, slot_tag.get(inc))
            if tag is None: untagged_copies += 1; continue
            if sym.get(inc) != tag: miss.append((inc, s, tag))
        if miss:
            tot['fn'] += 1; tot['inst'] += len(miss); names.add(fn.name)
            if has_stub: tot['stub'] += 1
            else: tot['nostub'] += 1; nostub_names.add(fn.name)
            print('%s: %s %s %s' % (path.split('/')[-1], fn.name, 'stub' if has_stub else 'NOSTUB', miss))
print('TOTAL fn-instances %d (with stub %d, without %d), words %d, distinct %d, distinct without stub %d, untagged copies %d'
      % (tot['fn'], tot['stub'], tot['nostub'], tot['inst'], len(names), len(nostub_names), untagged_copies))
sys.exit(1 if tot['fn'] else 0)
