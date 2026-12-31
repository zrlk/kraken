#!/usr/bin/env python3
"""mkp2.py: rewrite an scc-dom .s text's domain descriptor from SCCDOMP1 to SCCDOMP2 (the test units of
README.md). SCCDOMP1 is the 32-byte descriptor with the side tables: magic, version 1, and two rels to the
scc_dom_pairs_sm and scc_dom_pairs_gc tables. SCCDOMP2 is 16 bytes, magic and version 1: the pair records live
in the GC maps (maps version 3).

The rewrite changes the magic word, deletes the two rel words, and deletes both side tables (each its label and
exactly the words its n and w give: 2 + 3n + w for scc_dom_pairs_sm, 2 + 4n + w for scc_dom_pairs_gc). Nothing else in the text changes. Deterministic. It
refuses anything it does not recognise: the descriptor's label, magic and rel lines and each table label must
appear exactly once, the descriptor must be those lines with version 1 in place, and no reference to a table may remain."""
import re
import sys

P1 = '3553425108838335315'  # "SCCDOMP1"
P2 = '3625482702876263251'  # "SCCDOMP2"
DESC = ['scc_dom_desc:', '\t.quad ' + P1, '\t.quad 1', '\t.quad scc_dom_pairs_sm - .',
        '\t.quad scc_dom_pairs_gc - .']
TABLES = ('scc_dom_pairs_sm:', 'scc_dom_pairs_gc:')
Q = re.compile(r'^\t\.quad (.+)$')


def die(m):
    sys.exit('mkp2: ' + m)


def main():
    if len(sys.argv) != 3:
        die('usage: mkp2.py src dst')
    src, dst = sys.argv[1], sys.argv[2]
    lines = open(src).read().split('\n')
    for l in [x for x in DESC if x != '\t.quad 1'] + list(TABLES):
        if lines.count(l) != 1:
            die('expected exactly one %r, found %d' % (l, lines.count(l)))
    d = lines.index(DESC[0])
    if lines[d:d + len(DESC)] != DESC:
        die('the descriptor is not magic SCCDOMP1, version 1, then the two table rels')
    # Each table: its label, then n and w, then n entries of k words, then w words (k = 3, then 4).
    e = d + len(DESC)
    for label, k in zip(TABLES, (3, 4)):
        if lines[e] != label:
            die('expected %s at line %d' % (label, e + 1))
        hw = [Q.match(l) for l in lines[e + 1:e + 3]]
        if len(hw) != 2 or not all(hw):
            die('%s has no n and w words' % label)
        size = 2 + k * int(hw[0].group(1)) + int(hw[1].group(1))
        if not all(Q.match(l) for l in lines[e + 1:e + 1 + size]) or Q.match(lines[e + 1 + size]):
            die('%s is not exactly its %d words' % (label, size))
        e += 1 + size
    new = lines[:d] + [DESC[0], '\t.quad ' + P2, '\t.quad 1'] + lines[e:]
    left = [l for l in new if 'scc_dom_pairs_' in l]
    if left:
        die('a reference to a side table remains: %r' % left[0])
    open(dst, 'w').write('\n'.join(new))
    print('mkp2: %s -> %s: SCCDOMP2, %d lines deleted' % (src, dst, len(lines) - len(new)))


main()
