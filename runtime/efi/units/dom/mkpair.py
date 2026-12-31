#!/usr/bin/env python3
"""mkpair.py: rewrite one pair record of an scc-dom .s text's GC maps (maps version 3), and leave that entry the
only one with pair records (README.md). Usage:
    mkpair.py --entry N --kind K --record I --name W --target W src dst

The v3 block, one value per `.quad` line: `.quad 3`, N, R, F; N entries of 8 words (pt, kind, n_roots,
first_root, n_derived, n_saves, n_pairs, n_handles); then R root words. An entry's pair records are the
2 * n_pairs root words from first_root + n_roots + 2 * n_derived + n_saves (gctab_x64.cc, SccGcEntryPairs).
Record I of entry N becomes (name, target); every other entry's n_pairs becomes 0, so no root word moves.

Deterministic. It refuses anything else: no or several scc_gc_maps labels, a non-`.quad` line, a header word
other than 3, F bit 0 clear, a block whose length is not 4 + 8N + R, an entry out of range, a kind word other
than K, I >= n_pairs, a record past R, or a record word that another entry's words also cover."""
import argparse
import re
import sys

Q = re.compile(r'^\t\.quad (.+)$')
LABEL = re.compile(r'^[A-Za-z_.][A-Za-z0-9_.$]*:$')


def die(m):
    sys.exit('mkpair: ' + m)


def main():
    ap = argparse.ArgumentParser()
    for a in ('--entry', '--kind', '--record', '--name', '--target'):
        ap.add_argument(a, type=int, required=True)
    ap.add_argument('src')
    ap.add_argument('dst')
    a = ap.parse_args()
    lines = open(a.src).read().split('\n')
    starts = [i for i, l in enumerate(lines) if l == 'scc_gc_maps:']
    if len(starts) != 1:
        die('expected exactly one scc_gc_maps: label, found %d' % len(starts))
    s = e = starts[0] + 1
    while e < len(lines) and not LABEL.match(lines[e]):
        e += 1
    ms = [Q.match(l) for l in lines[s:e]]
    if not all(ms):
        die('non-.quad line in scc_gc_maps')
    v = [m.group(1) for m in ms]
    if v[:1] != ['3'] or int(v[3]) & 1 != 1:
        die('not maps v3 with F bit 0 set (header %r)' % v[:4])
    n, r = int(v[1]), int(v[2])
    if len(v) != 4 + 8 * n + r:
        die('block is %d words, want 4+8*%d+%d' % (len(v), n, r))
    ent = [[int(x) for x in v[5 + 8 * i: 12 + 8 * i]] for i in range(n)]  # kind .. n_handles
    if not 0 <= a.entry < n or ent[a.entry][0] != a.kind or not 0 <= a.record < ent[a.entry][5]:
        die('entry %d: no such entry, kind word not %d, or no record %d' % (a.entry, a.kind, a.record))
    kind, nr, fr, nd, ns, npairs, nh = ent[a.entry]
    w = fr + nr + 2 * nd + ns + 2 * a.record
    if w + 2 > r:
        die('record words %d-%d run past R=%d' % (w, w + 1, r))
    for i, (_, nr2, fr2, nd2, ns2, np2, _) in enumerate(ent):
        if i != a.entry and fr2 < w + 2 and w < fr2 + nr2 + 2 * nd2 + ns2 + 2 * np2:
            die('record words %d-%d are also entry %d\'s' % (w, w + 1, i))
    for i in range(n):
        v[4 + 8 * i + 6] = v[4 + 8 * i + 6] if i == a.entry else '0'
    v[4 + 8 * n + w: 4 + 8 * n + w + 2] = [str(a.name), str(a.target)]
    open(a.dst, 'w').write('\n'.join(lines[:s] + ['\t.quad ' + x for x in v] + lines[e:]))
    print('mkpair: %s -> %s: entry %d record %d = (%d, %d) at root word %d; n_pairs 0 elsewhere' %
          (a.src, a.dst, a.entry, a.record, a.name, a.target, w))


main()
