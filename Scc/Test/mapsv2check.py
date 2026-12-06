#!/usr/bin/env python3
"""Static check of scc_gc_maps format version 2 in an x86-64 assembler text (untrusted test).

Usage: mapsv2check.py FILE.s ... [--v1 REF.s]

Decodes the maps (derivchk.decode_maps) and checks, per entry, what a version-2 reader refuses
and the producer rules the reader cannot see:

* REFUSED: words do not fit in R; more than 5 save words; save words on a frameless entry; a slot
  root at a frameless entry below offset 16 or at a ret (descriptor version 2); a save
  word of a register that is not callee-saved, a register saved twice, an offset not a multiple
  of 8; a derived pair with a word that is not heap-tagged, or whose base is not one of the
  entry's heap roots; a call entry with a stack-tagged callee-saved register root; a kind other
  than 0-2 or other kind bits.
* SAVES: the save words of an entry differ from the function's prologue saves in the text (the
  `movq %rbx|%r12-%r15, off(%rbp)` stores before the first body label), for a body block entry or
  a call; or an entry before the saves carries save words: the function symbol, the stack check
  (`.chk`, before the frame and the save stores, where the callee-saved registers still hold the
  caller's values), the grow stub's call, or a frameless entry (W-R2).
* SAVE-ROOT: a save slot is listed as a root of an entry (W-R2).
* V1-DIFF (with --v1 REF.s, a version-1 text of the same unit): an entry's pt, kind or roots
  differ from the version-1 entry at the same index (a zero-count version 2 must read back as
  the version-1 tables).

Exit status 1 if anything is reported, else 0.
"""
import importlib.util
import os
import re
import sys

_spec = importlib.util.spec_from_file_location(
    'derivchk', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'derivchk.py'))
derivchk = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(derivchk)

CALLEE_SAVED = {'rbx': 3, 'r12': 12, 'r13': 13, 'r14': 14, 'r15': 15}
MAX_SAVES = 5


def maps_words(lines):
    """The .quad tokens of the scc_gc_maps table."""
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
    return words


def prologue_saves(fn):
    """{(reg number, off)} of fn's prologue stores of callee-saved registers to its frame: the
    items before the first label after the stack check's continuation (`.chk`)."""
    out, seen_chk = set(), False
    for kind, it in fn.items:
        if kind == 'L':
            if it.endswith('.chk'):
                seen_chk = True
            elif seen_chk:
                break
            continue
        m = re.match(r'^movq %(\w+), (-?\d+)\(%rbp\)$', it)
        if m and m.group(1) in CALLEE_SAVED:
            out.add((CALLEE_SAVED[m.group(1)], int(m.group(2))))
    return out


def entry_refusals(e, r):
    """The reasons a reader refuses entry e (R words in all)."""
    why = []
    if e.kind > 2:
        why.append('kind %d' % e.kind)
    if e.first + e.n_roots + 2 * e.n_derived + e.n_saves > r:
        why.append('words do not fit')
    if e.n_saves > MAX_SAVES:
        why.append('%d save words' % e.n_saves)
    if e.n_saves and e.frameless:
        why.append('save words on a frameless entry')
    # descriptor version 2: a frameless entry's slots are relative to the record the prologue
    # will build, so only the incoming stack parameters (16 + 8j) can be there; a ret has none
    for w in e.roots:
        if w % 4 >= 2 and (e.kind == 2 or e.frameless and (w - w % 4) // 4 < 16):
            why.append('slot %d at a %s' % ((w - w % 4) // 4, 'ret' if e.kind == 2 else 'frameless entry'))
    regs = [w % 64 for w in e.saves]
    for w in e.saves:
        n = w % 64
        if n not in CALLEE_SAVED.values():
            why.append('save of register %d' % n)
        if ((w - n) // 64) % 8:
            why.append('save offset %d' % ((w - n) // 64))
    if len(set(regs)) != len(regs):
        why.append('a register saved twice')
    for dw, bw in e.pairs:
        if dw % 2 or bw % 2:
            why.append('pair (%d, %d) not heap-tagged' % (dw, bw))
        elif bw not in e.roots:
            why.append('pair base %d not a root' % bw)
    if e.kind == 1:
        for w in e.roots:
            if w % 4 == 1 and w // 4 in CALLEE_SAVED.values():
                why.append('stack address in callee-saved register %d at a call' % (w // 4))
    return why


def check(path, ref=None):
    """Findings for one text."""
    lines = open(path).read().split('\n')
    fns, _ = derivchk.parse(path, 'x64')
    version, ents, r = derivchk.decode_maps(maps_words(lines))
    found = []
    if version != 2:
        return [('REFUSED', '-', 'maps version %d' % version)]
    owner = {}
    for fn in fns:
        for kind, it in fn.items:
            if kind == 'L':
                owner[it] = fn
        owner[fn.name] = fn
    grow_ra = set()
    for fn in fns:
        it = fn.items
        for j, (kind, x) in enumerate(it):
            if kind == 'L' and x.endswith('.stk'):
                k = next((i for i in range(j, len(it)) if it[i][0] == 'I' and it[i][1].startswith('call')), None)
                if k is not None and k + 1 < len(it) and it[k + 1][0] == 'L':
                    grow_ra.add(it[k + 1][1])
    for e in ents:
        for why in entry_refusals(e, r):
            found.append(('REFUSED', e.label, why))
        fn = owner.get(e.label)
        if fn is None:
            continue
        pre = e.frameless or e.label == fn.name or e.label.endswith('.chk')
        want = set() if (pre or e.label in grow_ra) else prologue_saves(fn)
        got = {(w % 64, (w - w % 64) // 64) for w in e.saves}
        if got != want:
            found.append(('SAVES', e.label, 'tables %s, text %s' % (sorted(got), sorted(want))))
        slots = {off for _, off in prologue_saves(fn)}
        for w in e.roots:
            if w % 4 >= 2 and (w - w % 4) // 4 in slots:
                found.append(('SAVE-ROOT', e.label, 'slot %d' % ((w - w % 4) // 4)))
    if ref is not None:
        v, ref_ents, _ = derivchk.decode_maps(maps_words(open(ref).read().split('\n')))
        if len(ref_ents) != len(ents):
            found.append(('V1-DIFF', '-', '%d entries, version 1 has %d' % (len(ents), len(ref_ents))))
        for a, b in zip(ents, ref_ents):
            if (a.label, a.kind, a.frameless, a.roots) != (b.label, b.kind, b.frameless, b.roots):
                found.append(('V1-DIFF', a.label, 'kind %d roots %s, version 1: %s kind %d roots %s'
                              % (a.kind, a.roots, b.label, b.kind, b.roots)))
    return found


def main():
    args, ref = sys.argv[1:], None
    if '--v1' in args:
        i = args.index('--v1')
        ref = args[i + 1]
        args = args[:i] + args[i + 2:]
    bad = 0
    for path in args:
        found = check(path, ref)
        print('%s: %d findings' % (path, len(found)))
        for f in found:
            print('  %s %s %s' % f)
        bad += len(found)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
