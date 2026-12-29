#!/usr/bin/env python3
"""mkext.py: rewrite an scc .s text so that one GC table the descriptor names lies outside the descriptor's
read-only segment (the extent rule's test units; README.md). Applied after mkv3.py.

--move T (T: maps, succs or stackmap) puts the table's block in .data (the writable segment) and returns to
.section .rodata after it; --roots-plus K adds K to the maps header's R word (the root words then run past
the segment's end, while every entry still indexes inside R); --ms-ret-out points the descriptor's ms_ret word
at scc_gc_rseq (read-only data, outside the text).

Deterministic. It refuses anything it does not recognise (a label that is not there exactly once, a header
word that is not a `.quad` number)."""
import argparse
import re
import sys

LABEL = re.compile(r'^[A-Za-z_.][A-Za-z0-9_.$]*:$')


def die(m):
    sys.exit('mkext: ' + m)


def at(lines, label):
    i = [k for k, l in enumerate(lines) if l == label + ':']
    if len(i) != 1:
        die('expected exactly one %s: label, found %d' % (label, len(i)))
    return i[0]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('src')
    ap.add_argument('dst')
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--move', choices=['maps', 'succs', 'stackmap'])
    g.add_argument('--roots-plus', type=int)
    g.add_argument('--ms-ret-out', action='store_true')
    a = ap.parse_args()
    lines = open(a.src).read().split('\n')
    if a.move:
        s = at(lines, {'maps': 'scc_gc_maps', 'succs': 'scc_gc_succs', 'stackmap': 'scc_stackmap'}[a.move])
        e = s + 1
        while e < len(lines) and not LABEL.match(lines[e]) and not lines[e].startswith('\t.section'):
            e += 1
        lines[e:e] = ['\t.section .rodata', '\t.balign 8']
        lines[s:s] = ['\t.data', '\t.balign 8']
    elif a.roots_plus is not None:
        s = at(lines, 'scc_gc_maps')
        m = re.match(r'^\t\.quad (\d+)$', lines[s + 3])
        if not m:
            die('maps header word R is not a .quad number: %r' % lines[s + 3])
        lines[s + 3] = '\t.quad %d' % (int(m.group(1)) + a.roots_plus)
    else:
        d = at(lines, 'scc_gc_desc')
        if lines[d + 10] != '\t.quad .Lscc_rt_morestack.ret - .':
            die('descriptor word 9 is not ms_ret: %r' % lines[d + 10])
        lines[d + 10] = '\t.quad scc_gc_rseq - .'
    open(a.dst, 'w').write('\n'.join(lines))


main()
