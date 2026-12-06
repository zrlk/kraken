#!/usr/bin/env python3
"""Compare the stack-map tables (scc_stackmap) of two x86-64 texts per function (untrusted).

Usage: tools/be_maps.py [--refs] REF.s NEW.s [FUNC ...]

Each table entry (a call's safepoint, or a grow stub's) is attributed to the function whose
text holds its label; for every function the sequence of entries (stack slot offsets, heap
slot offsets), in table order, must be the same in both texts. Labels are not compared (their
numbers differ between emitters). With FUNC arguments only those functions are compared, else
every function of REF. Also checks that NEW lists no slot offset outside the offsets REF lists
for that function (so no save word or freed slot ever appears in a map). Functions the IR passes rewrote (inlining, loops, clean-up: their comments
in NEW) get the save-word check only. With --refs (scc-be-x64 --be-level 5, references in
callee-saved registers), each entry's heap offsets in NEW need only be a subset of REF's (a
reference kept in a register leaves its slot unlisted); stack offsets stay equal. Exit 0 when
equal.
"""
import re, sys

def rewritten(path):
    """The functions the back end's IR passes rewrote (their text has the passes' comments)."""
    out, cur = set(), None
    for l in open(path).read().split('\n'):
        s = l.strip()
        m = re.match(r'\.type\s+([^,]+),\s*@function', s)
        if m: cur = m.group(1)
        if cur and any(k in s for k in ('scc-be-x64: inlined', 'scc-be-x64: self tail call as a loop', 'scc-be-x64: cleaned up')):
            out.add(cur)
    return out

def saves(path):
    """The save words of each function: the stores of %rbx, %r12-%r15 to d(%rbp) right after the
    prologue's subq."""
    out, cur, state = {}, None, 0
    for l in open(path).read().split('\n'):
        s = l.strip()
        m = re.match(r'\.type\s+([^,]+),\s*@function', s)
        if m: cur, state = m.group(1), 0; continue
        if cur is None: continue
        if state == 0 and s.startswith('subq $') and s.endswith(', %rsp'): state = 1; continue
        if state == 1:
            m = re.match(r'movq %(rbx|r12|r13|r14|r15), (-\d+)\(%rbp\)$', s)
            if m: out.setdefault(cur, set()).add(int(m.group(2)))
            else: state = 2
    return out

def maps(path):
    lines = open(path).read().split('\n')
    owner, cur = {}, None
    for l in lines:
        s = l.strip()
        m = re.match(r'\.type\s+([^,]+),\s*@function', s)
        if m: cur = m.group(1)
        m = re.match(r'^([^\s:]+):$', s)
        if m and cur: owner[m.group(1)] = cur
        if s.startswith('.section .rodata') or s == '.data': cur = None
    try:
        i = next(k for k, l in enumerate(lines) if l.strip() == 'scc_stackmap:')
    except StopIteration:
        return {}
    qs = []
    for l in lines[i + 1:]:
        s = l.strip()
        if not s.startswith('.quad '): break
        qs.append([x.strip() for x in s[6:].split(',')])
    n = int(qs[0][0]); ents = qs[1:1 + n]; offs = [int(q[0]) for q in qs[1 + n:]]
    out = {}
    for lab, ns, nh, first in ents:
        lab = lab.split(' - ')[0]; ns, nh, first = int(ns), int(nh), int(first)
        f = owner.get(lab, '?')
        out.setdefault(f, []).append((tuple(offs[first:first + ns]), tuple(offs[first + ns:first + ns + nh])))
    return out

args = sys.argv[1:]
refs = bool(args) and args[0] == '--refs'
if refs: args = args[1:]
ref, new = maps(args[0]), maps(args[1])
fs = args[2:] or sorted(ref)
skip = rewritten(args[1])

def same(a, b):
    if not refs: return a == b
    return len(a) == len(b) and all(x[0] == y[0] and set(y[1]) <= set(x[1]) for x, y in zip(a, b))

bad = 0
for f in fs:
    if f in skip: continue
    if not same(ref.get(f, []), new.get(f, [])):
        print(f"maps differ in {f}: {len(ref.get(f, []))} vs {len(new.get(f, []))} entries"); bad += 1
for f, es in new.items():
    if f in skip: continue
    allowed = {o for e in ref.get(f, []) for part in e for o in part}
    extra = {o for e in es for part in e for o in part} - allowed
    if extra:
        print(f"{f}: offsets {sorted(extra)} in NEW's maps only"); bad += 1
for f, ws in saves(args[1]).items():
    listed = {o for e in new.get(f, []) for part in e for o in part}
    if ws & listed:
        print(f"{f}: save words {sorted(ws & listed)} in a map"); bad += 1
sys.exit(1 if bad else 0)
