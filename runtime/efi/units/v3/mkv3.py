#!/usr/bin/env python3
"""mkv3.py: rewrite an scc .s text's scc_gc_maps block from maps version 2 to version 3 (the P-C reader's test
units; README.md). No compiler emits maps v3 yet, so these units are hand-made from committed scc output.

The v2 block, as scc emits it (one value per `.quad` line): `.quad 2`, `.quad N`, `.quad R`, then N entries of 6
lines (pt, kind, n_roots, first_root, n_derived, n_saves), then R root-word lines, ending at the next label.
v3: `.quad 3`, N, R + extra, F; each entry gains two lines, n_pairs and n_handles (0 unless
--entry selects it); optional extra root words are appended after the R root words.

Deterministic: the same input and arguments give the same bytes. It refuses anything it does not recognise
(no or several scc_gc_maps labels, a line that is not `.quad`, a header word other than 2, a block whose length
is not 3 + 6N + R)."""
import argparse
import re
import sys

Q = re.compile(r'^\t\.quad (.+)$')
LABEL = re.compile(r'^[A-Za-z_.][A-Za-z0-9_.$]*:$')


def die(m):
    sys.exit('mkv3: ' + m)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('src')
    ap.add_argument('dst')
    ap.add_argument('--flags', type=lambda s: int(s, 0), default=0, help='the F word (bit 0: a domain unit)')
    ap.add_argument('--entry', type=int, default=None, help='the entry --pairs and --handles apply to')
    ap.add_argument('--entry-last', action='store_true',
                    help='the entry is the last one whose words (roots, derived pairs, saves) end at R, so that '
                         'its pair records are the --extra-roots words')
    ap.add_argument('--pairs', type=int, default=0)
    ap.add_argument('--handles', type=int, default=0)
    ap.add_argument('--extra-roots', default='', help='comma list of words appended to the root words (R grows)')
    ap.add_argument('--version', type=int, default=3)
    a = ap.parse_args()
    lines = open(a.src).read().split('\n')
    starts = [i for i, l in enumerate(lines) if l == 'scc_gc_maps:']
    if len(starts) != 1:
        die('expected exactly one scc_gc_maps: label, found %d' % len(starts))
    s = starts[0] + 1
    e = s
    while e < len(lines) and not LABEL.match(lines[e]):
        e += 1
    vals = []
    for l in lines[s:e]:
        m = Q.match(l)
        if not m:
            die('non-.quad line in scc_gc_maps: %r' % l)
        vals.append(m.group(1))
    if not vals or vals[0] != '2':
        die('not maps v2 (header word %r)' % (vals[0] if vals else None))
    n, r = int(vals[1]), int(vals[2])
    if len(vals) != 3 + 6 * n + r:
        die('block is %d words, want 3+6*%d+%d' % (len(vals), n, r))
    if a.entry_last:
        if a.entry is not None:
            die('--entry and --entry-last')
        ends = [i for i in range(n)
                if sum(int(vals[3 + 6 * i + k]) for k in (2, 3)) + 2 * int(vals[3 + 6 * i + 4]) +
                int(vals[3 + 6 * i + 5]) == r]
        if not ends:
            die('no entry ends at R')
        a.entry = ends[-1]
    if a.entry is not None and not 0 <= a.entry < n:
        die('--entry out of range')
    extra = [x for x in a.extra_roots.split(',') if x]
    out = [str(a.version), str(n), str(r + len(extra)), str(a.flags)]
    for i in range(n):
        out += vals[3 + 6 * i: 3 + 6 * i + 6]
        out += [str(a.pairs if i == a.entry else 0), str(a.handles if i == a.entry else 0)]
    out += vals[3 + 6 * n:] + extra
    new = lines[:s] + ['\t.quad ' + v for v in out] + lines[e:]
    open(a.dst, 'w').write('\n'.join(new))
    print('mkv3: %s -> %s: v%d N=%d R=%d F=%#x entry=%s pairs=%d handles=%d extra=%d' %
          (a.src, a.dst, a.version, n, r + len(extra), a.flags, a.entry, a.pairs, a.handles, len(extra)))


main()
