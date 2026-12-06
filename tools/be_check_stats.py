#!/usr/bin/env python3
"""Count the functions of scc-be-x64 texts by how they were emitted (untrusted).

Usage: tools/be_check_stats.py FILE.s ...

Per text and in total: user functions (wc_*) allocated and checked, emitted spill-all after a
refusal of the checker (`scc-be-x64: unchecked`, with the reason's first words), and spill-all
for other reasons (not handled by the allocator). Runtime routines (scc_rt_*) are not counted.
"""
import collections, re, sys

tot = collections.Counter(); why = collections.Counter()
for path in sys.argv[1:]:
    c = collections.Counter(); cur = None; pend = None
    for l in open(path):
        s = l.strip()
        m = re.match(r'# scc-be-x64: unchecked, spill-all: (.*)', s)
        if m: pend = m.group(1); continue
        m = re.match(r'\.type\s+([^,]+),\s*@function', s)
        if m:
            cur = m.group(1)
            if cur.startswith('scc_rt_') or not cur.startswith('wc_'): pend = None; continue
            if pend is not None:
                c['refused'] += 1
                r = re.sub(r'Scc\.Be\.Loc\.\S+|-?\d+', 'N', pend)
                why[r[:90]] += 1
            else:
                c['fn'] += 1
            pend = None
    tot.update(c)
    print(f"{path}: {c['fn']} checked or allocated, {c['refused']} refused")
print(f"total: {tot['fn']} checked or allocated, {tot['refused']} refused")
for r, n in why.most_common(): print(f"  {n:5d}  {r}")
