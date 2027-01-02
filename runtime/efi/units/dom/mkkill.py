#!/usr/bin/env python3
"""mkkill.py: insert a domain kill call into an scc-dom .s text (maps version 3) at the start of a block, and keep
every table the loader and the in-kernel checks read for a call point consistent (README.md). Usage:
    mkkill.py --block B --like X --label K --dom-slot S --pad P [--scope-name OLD NEW]
              [--store-pair NAME TARGET BUF J] src dst

At the line after `B:` it inserts `movq S(%rbp), %rdi`, `call scc_rt_dom_kill` and `K:` (the call's return point,
a new block). The tables:
  - scc_gc_maps (`.quad 3`, N, R, F; N entries of 8 words: pt, kind, n_roots, first_root, n_derived, n_saves,
    n_pairs, n_handles; then R root words): X's entries (a kind 1 and a kind 0, in that order) are copied as K's,
    inserted just before X's (the lookup is a binary search on pt, gctab_x64.cc :200), with their words appended at
    the end of the root words (first_root R and R + w); N and R updated; no other entry's words move.
  - scc_stackmap (count; entries `ret - scc_text_start, nStack, nHeap, first`; then offset words): X's entry copied
    as K's, just before it; the count + 1.
  - scc_gc_succs (M, K; M entries blk, n_next, first_next; K successor words): B's one successor must be X; it
    becomes K, and the new block K (one successor, X) is inserted after B, its word appended; M and K updated.
  - The one `.zero Z` before `.Lgw0:` becomes `.zero Z - P` (P: the bytes inserted; mk.sh checks that the linked
    scc_text_end does not move).
With --scope-name, every pair record whose name word is OLD becomes NEW (a pair's bit 0 is SCOPED); at least one.
With --store-pair, right after `K:` it also inserts the stores of a frame pair into a buffer: the words at NAME(%rbp)
and TARGET(%rbp) go to elements J and J + 1 of the buffer whose pointer is at BUF(%rbp) (element i at -16 - 8i from
the pointer, the trace words' order), through %rax and %rcx, which no call point after K reads. No call is added, so
no table changes; P must count these 20 bytes too (five 4-byte movq: every displacement fits in 8 bits).

Deterministic. It refuses anything else: a label that is not there exactly once, K already present, a table that
does not parse as above, X without exactly a kind 1 then a kind 0 entry, B's block not having exactly the one
successor X, no `.zero` before `.Lgw0:`, Z < P, --scope-name matching no record, or --store-pair with J < 0, J > 12 or
a slot that is not a negative multiple of 8 or is below -128 (a displacement past 8 bits makes a movq longer than 4
bytes)."""
import argparse
import re
import sys

Q = re.compile(r'^\t\.quad (.+)$')
LABEL = re.compile(r'^[A-Za-z_.][A-Za-z0-9_.$]*:$')


def die(m):
    sys.exit('mkkill: ' + m)


def block(lines, name):
    starts = [i for i, l in enumerate(lines) if l == name + ':']
    if len(starts) != 1:
        die('expected exactly one %s: label, found %d' % (name, len(starts)))
    s = e = starts[0] + 1
    while e < len(lines) and Q.match(lines[e]):
        e += 1
    if e < len(lines) and not (LABEL.match(lines[e]) or lines[e] == '' or lines[e].startswith('\t.')):
        die('%s: a line that is not .quad inside the table' % name)
    return s, e, [Q.match(l).group(1) for l in lines[s:e]]


def main():
    ap = argparse.ArgumentParser()
    for a in ('--block', '--like', '--label'):
        ap.add_argument(a, required=True)
    ap.add_argument('--dom-slot', type=int, required=True)
    ap.add_argument('--pad', type=int, required=True)
    ap.add_argument('--scope-name', type=int, nargs=2)
    ap.add_argument('--store-pair', type=int, nargs=4)
    ap.add_argument('src')
    ap.add_argument('dst')
    a = ap.parse_args()
    lines = open(a.src).read().split('\n')
    for lab in (a.block, a.like):
        if lines.count(lab + ':') != 1:
            die('label %s: not there exactly once' % lab)
    if any(a.label in l for l in lines):
        die('label %s is already in the text' % a.label)
    pt = lambda lab: '%s - scc_text_start' % lab
    if a.store_pair:
        sn, st, sb, sj = a.store_pair
        if not 0 <= sj <= 12 or any(x >= 0 or x < -128 or x % 8 != 0 for x in (sn, st, sb)):
            die('--store-pair %r: want three negative multiples of 8 from -128 and 0 <= J <= 12 (8-bit displacements)'
                % (a.store_pair,))

    # scc_gc_maps
    s, e, v = block(lines, 'scc_gc_maps')
    if v[:1] != ['3'] or int(v[3]) & 1 != 1:
        die('not maps v3 with F bit 0 set (header %r)' % v[:4])
    n, r = int(v[1]), int(v[2])
    if len(v) != 4 + 8 * n + r:
        die('maps block is %d words, want 4+8*%d+%d' % (len(v), n, r))
    ents = [v[4 + 8 * i: 12 + 8 * i] for i in range(n)]
    roots = v[4 + 8 * n:]
    xs = [i for i, x in enumerate(ents) if x[0] == pt(a.like)]
    if len(xs) != 2 or xs[1] != xs[0] + 1 or [ents[i][1] for i in xs] != ['1', '0']:
        die('%s: want exactly a kind 1 then a kind 0 entry, found %r' % (a.like, [ents[i][1:2] for i in xs]))
    new, add = [], []
    for i in xs:
        kind, nr, fr, nd, ns, npr, nh = (int(w) for w in ents[i][1:])
        k = nr + 2 * nd + ns + 2 * npr
        new.append([pt(a.label), str(kind), str(nr), str(r + len(add)), str(nd), str(ns), str(npr), str(nh)])
        add += roots[fr:fr + k]
    ents[xs[0]:xs[0]] = new
    if a.scope_name:
        old, nw = (str(w) for w in a.scope_name)
        roots2 = roots + add
        hit = 0
        for x in ents:
            kind, nr, fr, nd, ns, npr, nh = (int(w) for w in x[1:])
            for p in range(npr):
                w = fr + nr + 2 * nd + ns + 2 * p
                if roots2[w] == old:
                    roots2[w] = nw
                    hit += 1
        if hit == 0:
            die('--scope-name %s: no pair record has that name word' % old)
        roots, add = roots2[:r], roots2[r:]
    v2 = ['3', str(n + 2), str(r + len(add)), v[3]] + [w for x in ents for w in x] + roots + add
    lines[s:e] = ['\t.quad ' + w for w in v2]

    # scc_stackmap
    s, e, v = block(lines, 'scc_stackmap')
    c = int(v[0])
    rows = v[1:1 + c]
    xr = [i for i, w in enumerate(rows) if w.startswith(pt(a.like) + ',')]
    if len(xr) != 1:
        die('scc_stackmap: want one entry for %s, found %d' % (a.like, len(xr)))
    rows.insert(xr[0], rows[xr[0]].replace(pt(a.like), pt(a.label), 1))
    lines[s:e] = ['\t.quad ' + w for w in [str(c + 1)] + rows + v[1 + c:]]

    # scc_gc_succs
    s, e, v = block(lines, 'scc_gc_succs')
    m, kk = int(v[0]), int(v[1])
    if len(v) != 2 + 3 * m + kk:
        die('succs block is %d words, want 2+3*%d+%d' % (len(v), m, kk))
    bl = [v[2 + 3 * i: 5 + 3 * i] for i in range(m)]
    nx = v[2 + 3 * m:]
    bi = [i for i, b in enumerate(bl) if b[0] == pt(a.block)]
    if len(bi) != 1 or bl[bi[0]][1] != '1' or nx[int(bl[bi[0]][2])] != pt(a.like):
        die('succs: %s must be one block with the one successor %s' % (a.block, a.like))
    nx[int(bl[bi[0]][2])] = pt(a.label)
    bl.insert(bi[0] + 1, [pt(a.label), '1', str(kk)])
    nx.append(pt(a.like))
    lines[s:e] = ['\t.quad ' + w for w in [str(m + 1), str(kk + 1)] + [w for b in bl for w in b] + nx]

    # the padding before the granule word
    g = lines.index('.Lgw0:') if lines.count('.Lgw0:') == 1 else die('.Lgw0: not there exactly once')
    z = re.match(r'^\t\.zero (\d+)$', lines[g - 1])
    if not z or int(z.group(1)) < a.pad:
        die('no `.zero Z` (Z >= %d) just before .Lgw0:' % a.pad)
    lines[g - 1] = '\t.zero %d' % (int(z.group(1)) - a.pad)

    # the code
    b = lines.index(a.block + ':')
    code = ['\tmovq %d(%%rbp), %%rdi' % a.dom_slot, '\tcall scc_rt_dom_kill', a.label + ':']
    if a.store_pair:
        code += ['\tmovq %d(%%rbp), %%rax' % sn, '\tmovq %d(%%rbp), %%rcx' % sb,
                 '\tmovq %%rax, %d(%%rcx)' % (-16 - 8 * sj),
                 '\tmovq %d(%%rbp), %%rax' % st, '\tmovq %%rax, %d(%%rcx)' % (-16 - 8 * (sj + 1))]
    lines[b + 1:b + 1] = code
    open(a.dst, 'w').write('\n'.join(lines))
    print('mkkill: %s -> %s: kill at %s, return point %s (maps N %d R %d, stackmap %d, succs %d/%d)%s%s' %
          (a.src, a.dst, a.block, a.label, n + 2, r + len(add), c + 1, m + 1, kk + 1,
           ' scoped %d -> %d' % tuple(a.scope_name) if a.scope_name else '',
           ' pair (%d, %d) -> %d(%%rbp)[%d]' % tuple(a.store_pair) if a.store_pair else ''))


main()
