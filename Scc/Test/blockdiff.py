#!/usr/bin/env python3
"""Compare two core texts (scc --emit-w output) block by block, modulo renamed blocks.

Usage: Scc/Test/blockdiff.py [--map OLD=NEW]... [--quiet] OLD.w NEW.w

A block is a column-1 `def`/`live def`/`type`/`proto` item up to the next one.  Every
`--map OLD=NEW` renames the identifier OLD to NEW in OLD.w (block names and every use), as when
a duplicated block is deleted and its callers call the kept copy.  Then, per block name:
  same      the block's text is equal in both;
  changed   the text differs (printed with a short diff);
  merged    two blocks of OLD.w map to one name: their texts must be equal (the deleted copy
            was an exact duplicate), else `conflict`;
  new/gone  only in NEW.w / only in OLD.w (a module that is now imported, or no longer).
The header line (`-- sce: from ...`) is ignored.  Exit status 0 when nothing is changed or in
conflict, 1 otherwise, 2 on a usage error.
"""
import difflib
import re
import sys

ITEM = re.compile(r'^(?:live )?(?:def|type|proto) ([A-Za-z_][A-Za-z0-9_]*)')


def blocks(text):
    out = []
    cur = None
    for line in text.split('\n'):
        if line.startswith('-- sce:'):
            continue
        m = ITEM.match(line)
        if m:
            cur = [m.group(1), [line]]
            out.append(cur)
        elif cur is not None:
            cur[1].append(line)
    res = []
    for name, lines in out:
        while lines and lines[-1].strip() == '':
            lines.pop()
        res.append((name, '\n'.join(lines)))
    return res


def rename(text, mapping):
    if not mapping:
        return text
    pat = re.compile(r'(?<![A-Za-z0-9_])(' + '|'.join(map(re.escape, mapping)) + r')(?![A-Za-z0-9_])')
    return pat.sub(lambda m: mapping[m.group(1)], text)


def main(argv):
    mapping = {}
    quiet = False
    args = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == '--map' and i + 1 < len(argv):
            k, sep, v = argv[i + 1].partition('=')
            if not sep or not k or not v:
                print('bad --map ' + argv[i + 1], file=sys.stderr)
                return 2
            mapping[k] = v
            i += 2
        elif a == '--quiet':
            quiet = True
            i += 1
        else:
            args.append(a)
            i += 1
    if len(args) != 2:
        print(__doc__.split('\n\n')[1], file=sys.stderr)
        return 2
    old = blocks(rename(open(args[0]).read(), mapping))
    new = blocks(open(args[1]).read())
    oldd = {}
    bad = 0
    merged = []
    for name, text in old:
        if name in oldd:
            if oldd[name] != text:
                print('conflict %s: two blocks of %s map to it with different texts' % (name, args[0]))
                bad += 1
            else:
                merged.append(name)
        else:
            oldd[name] = text
    newd = {}
    for name, text in new:
        if name in newd:
            print('duplicate %s in %s' % (name, args[1]))
            bad += 1
        newd[name] = text
    same = [n for n in newd if n in oldd and oldd[n] == newd[n]]
    changed = [n for n in newd if n in oldd and oldd[n] != newd[n]]
    added = [n for n in newd if n not in oldd]
    gone = [n for n in oldd if n not in newd]
    for n in changed:
        print('changed %s' % n)
        if not quiet:
            d = difflib.unified_diff(oldd[n].split('\n'), newd[n].split('\n'), 'old', 'new', n=1, lineterm='')
            for line in list(d)[:20]:
                print('  ' + line)
    bad += len(changed)
    print('blocks: same %d, changed %d, merged %d%s, new %d%s, gone %d%s' % (
        len(same), len(changed), len(merged), (' (' + ' '.join(merged) + ')') if merged else '',
        len(added), (' (' + ' '.join(added) + ')') if added and not quiet else '',
        len(gone), (' (' + ' '.join(gone) + ')') if gone and not quiet else ''))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
