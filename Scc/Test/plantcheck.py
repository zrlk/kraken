#!/usr/bin/env python3
"""Planted defects in fresh GC tables must fail derivchk.py and stackparam2.py (untrusted test).

The negative controls of the table checks. With the scc under test, compile a few test units
to assembler text, check that both checks pass on each unplanted file, then plant one defect per
copy and check that the named check fails on it with more findings of the named class than on
the unplanted file:

* drop-stack-word: a function symbol's map loses a tagged stack parameter word (16 + 8j);
  derivchk reports MISSING-STACK-PARAM, and stackparam2 reports the function;
* wrong-tag: that word's tag is flipped (heap and stack); derivchk reports MISSING-STACK-PARAM;
* stale-reg: the grow stub's return entry loses the save word of a tagged register parameter,
  which the stack check still lists; derivchk reports STALE-ROOT;
* derived (x64 wc_mix, arm wc_rdBE): a derived address is made live across a safe point by a
  copy into a listed slot (x64) or a load from the wrong word (arm); derivchk reports DERIVED.

The table plants edit the words of scc_gc_maps in the text (formats 1, 2 and 3, by the version word:
header words and entry width 3/5, 3/6 and 4/8; any other version is refused, never guessed; the text
need not assemble, both checks read it). Usage: plantcheck.py SCC [WORKDIR]. Prints one line per file
and plant; exit status 1 if an unplanted file fails or a plant is not detected.
`plantcheck.py --selftest` checks the format reading on synthetic tables (no scc): a version 3 table
is read with its 4-word header and 8-word entries (not as version 1), and versions 0 and 4 are refused.
"""
import os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
DERIVCHK = os.path.join(HERE, 'derivchk.py')
STACKPARAM2 = os.path.join(HERE, 'stackparam2.py')


def compile_unit(scc, arch, src, out, cwd=None):
    """Compile `src` (relative to the repository) for `arch` (host linux) to `out`."""
    r = subprocess.run([scc, '--arch', arch, '--host', 'linux', '-o', out, os.path.join(ROOT, src)],
                       cwd=cwd, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit('plantcheck: scc failed on %s (%s): %s' % (src, arch, r.stderr.strip()[:300]))


def run_check(script, arch, path):
    """Exit status and output of a check on one file."""
    r = subprocess.run([sys.executable, script, arch, path], capture_output=True, text=True)
    return r.returncode, r.stdout


def count(out, want):
    """The number of findings of class `want` in a check's output: derivchk's summary count, or
    (`want` None) stackparam2's reported words."""
    pat = r'TOTAL fn-instances \d+ .*?, words (\d+)' if want is None else want + r' (\d+)'
    m = re.search(pat, out)
    return int(m.group(1)) if m else 0


# --- scc_gc_maps as words --------------------------------------------------------------------

def maps_span(lines):
    """The line range [a, b) of the .quad lines of scc_gc_maps."""
    a = lines.index('scc_gc_maps:') + 1
    b = a
    while b < len(lines) and lines[b].strip().startswith('.quad'):
        b += 1
    return a, b


MAPS_LAYOUT = {1: (3, 5), 2: (3, 6), 3: (4, 8)}  # version: (header words, entry words)


def maps_layout(words):
    """(header words, entry width) of maps `words` by their version word; any other version is
    refused (exit), never read as another format. Version 3: header {3, N, R, F}, entries of v2's
    six words plus n_pairs and n_handles; an entry's pair records follow its root words in the
    shared array, so root indices and firstRoot keep their meaning."""
    v = int(words[0])
    if v not in MAPS_LAYOUT:
        sys.exit('plantcheck: scc_gc_maps version %d is not 1, 2 or 3' % v)
    return MAPS_LAYOUT[v]


def hdr(words):
    """The number of header words of maps `words`."""
    return maps_layout(words)[0]


def read_maps(lines):
    """(words, entry width, number of entries) of scc_gc_maps; words are text tokens."""
    a, b = maps_span(lines)
    words = [t.strip() for ln in lines[a:b] for t in ln.strip()[5:].split(',')]
    return words, maps_layout(words)[1], int(words[1])


def write_maps(lines, words):
    """The lines with scc_gc_maps replaced by `words`, one .quad per word."""
    a, b = maps_span(lines)
    return lines[:a] + ['\t.quad %s' % w for w in words] + lines[b:]


def entries(words, ew, n):
    """Per entry: (index, label, kind word, first root, number of roots)."""
    out = []
    for i in range(n):
        h = hdr(words)
        f = words[h + ew * i:h + ew * (i + 1)]
        out.append((i, f[0].split(' - ')[0].strip(), int(f[1]), int(f[3]), int(f[2])))
    return out


def root_index(words, ew, n, k):
    """The index in `words` of root word k."""
    return hdr(words) + ew * n + k


def drop_root(words, ew, n, entry, k):
    """Remove root word k (of `entry`) from the shared root words."""
    i, h = entry[0], hdr(words)
    w = list(words)
    del w[root_index(words, ew, n, k)]
    w[h + ew * i + 2] = str(entry[4] - 1)
    for j in range(n):
        if int(w[h + ew * j + 3]) > k:
            w[h + ew * j + 3] = str(int(w[h + ew * j + 3]) - 1)
    w[2] = str(int(w[2]) - 1)
    return w


def is_slot(r, lo=None):
    """Whether root word r is a slot (at offset >= lo, if given)."""
    t = r % 4
    return t >= 2 and (lo is None or (r - t) // 4 >= lo)


# --- plants -----------------------------------------------------------------------------------

def find_entry(words, ew, n, want):
    """The first entry and root index k with want(entry, root word) true."""
    for e in entries(words, ew, n):
        for k in range(e[3], e[3] + e[4]):
            if want(e, int(words[root_index(words, ew, n, k)])):
                return e, k
    return None


def entry_labels(lines):
    """The labels at a function symbol's address: the symbol and the labels right after it."""
    syms = {s.split()[1].rstrip(',') for s in lines if s.strip().startswith('.type') and 'function' in s}
    out = set()
    for i, s in enumerate(lines):
        if s.endswith(':') and s[:-1] in syms:
            j = i
            while j < len(lines) and (lines[j].endswith(':') or not lines[j].strip()
                                      or lines[j].strip().startswith(('.', '#', '//')) and not lines[j].endswith(':')):
                if lines[j].endswith(':'):
                    out.add(lines[j][:-1])
                j += 1
    return out


def symbol_stack_word(lines):
    """A function entry's map (frameless kind 0, keyed at a label at the symbol's address) and its
    first stack parameter root."""
    syms = entry_labels(lines)
    words, ew, n = read_maps(lines)
    hit = find_entry(words, ew, n, lambda e, r: e[1] in syms and e[2] & 256 and is_slot(r, 16))
    return words, ew, n, hit


def plant_drop_stack_word(lines):
    words, ew, n, hit = symbol_stack_word(lines)
    return hit and write_maps(lines, drop_root(words, ew, n, *hit))


def plant_wrong_tag(lines):
    words, ew, n, hit = symbol_stack_word(lines)
    if not hit:
        return None
    w = list(words)
    i = root_index(words, ew, n, hit[1])
    w[i] = str(int(w[i]) ^ 1)
    return write_maps(lines, w)


def plant_stale_reg(lines):
    """The grow stub's return entry (kind 1 at a label after a .stk / .stack_grow label) loses a
    negative save-area slot root."""
    words, ew, n = read_maps(lines)
    stub_ret = set()
    for i, s in enumerate(lines):
        if s.endswith(('.stk:', '.stack_grow:')):
            for t in lines[i + 1:i + 40]:
                if t.endswith(':'):
                    stub_ret.add(t[:-1]); break
    hit = find_entry(words, ew, n, lambda e, r: e[1] in stub_ret and e[2] & 255 == 1 and is_slot(r)
                     and (r - r % 4) // 4 < 0)
    return hit and write_maps(lines, drop_root(words, ew, n, *hit))


def plant_text(pattern, repl):
    """A plant that rewrites the first match of `pattern` in the text."""
    def plant(lines):
        s = '\n'.join(lines)
        t = re.sub(pattern, repl, s, count=1, flags=re.M)
        return t != s and t.split('\n')
    return plant


UNITS = [  # (name, arch, source, cwd)
    ('x64_stackparams', 'x64', 'Scc/Test/stackparams.w', None),
    ('x64_spill', 'x64', 'Scc/Test/spill.w', None),
    ('arm_stackparams', 'arm', 'Scc/Test/stackparams.w', None),
    ('arm_t_arp', 'arm', 'Scc/Test/ping/t_arp.u', 'Scc/Test/ping'),
]

PLANTS = [  # (unit, plant name, plant, check, what it must report)
    ('x64_stackparams', 'drop-stack-word', plant_drop_stack_word, 'derivchk', 'MISSING-STACK-PARAM'),
    ('x64_stackparams', 'drop-stack-word', plant_drop_stack_word, 'stackparam2', None),
    ('x64_stackparams', 'wrong-tag', plant_wrong_tag, 'derivchk', 'MISSING-STACK-PARAM'),
    ('x64_stackparams', 'stale-reg', plant_stale_reg, 'derivchk', 'STALE-ROOT'),
    ('arm_stackparams', 'drop-stack-word', plant_drop_stack_word, 'derivchk', 'MISSING-STACK-PARAM'),
    ('arm_stackparams', 'drop-stack-word', plant_drop_stack_word, 'stackparam2', None),
    ('arm_stackparams', 'wrong-tag', plant_wrong_tag, 'derivchk', 'MISSING-STACK-PARAM'),
    ('arm_stackparams', 'stale-reg', plant_stale_reg, 'derivchk', 'STALE-ROOT'),
    ('x64_spill', 'derived wc_mix',
     plant_text(r'^(\.Lwc_mix\.x0:\n\tmovq %rax, -152\(%rbp\)\n)',
                r'\1\tmovq -88(%rbp), %rdx\n\tmovq %rdx, -96(%rbp)\n'), 'derivchk', 'DERIVED'),
    ('arm_t_arp', 'derived wc_rdBE',
     plant_text(r'^(\.L\d+_wc_rdBE\.0_entry:\n\t)ldr x9, \[sp, #32\]$', r'\1ldr x9, [sp]'),
     'derivchk', 'DERIVED'),
]

SCRIPTS = {'derivchk': DERIVCHK, 'stackparam2': STACKPARAM2}


def selftest():
    """The format reading on synthetic maps text (no scc). Returns True if every check holds."""
    def text(ws):
        return ['scc_gc_maps:'] + ['\t.quad %s' % w for w in ws] + ['scc_gc_succs:']
    # version 3 (F = 1, a domain unit, so a pair record is legal): 2 entries; A has roots {26, 34}
    # and 1 pair record (2 words), B has root {18}
    v3 = ['3', '2', '5', '1',
          '.LA - scc_text_start', '1', '2', '0', '0', '0', '1', '0',
          '.LB - scc_text_start', '257', '1', '4', '0', '0', '0', '0',
          '26', '34', '9', '12', '18']
    v2 = ['2', '2', '3',
          '.LA - scc_text_start', '1', '2', '0', '0', '0',
          '.LB - scc_text_start', '257', '1', '2', '0', '0',
          '26', '34', '18']
    ok = True
    def chk(name, cond):
        nonlocal ok
        print('selftest %s: %s' % (name, 'ok' if cond else 'FAIL')); ok &= bool(cond)
    for tag, ws in (('v3', v3), ('v2', v2)):
        words, ew, n = read_maps(text(ws))
        es = entries(words, ew, n)
        chk('%s layout' % tag, (hdr(words), ew, n) == ((4, 8, 2) if tag == 'v3' else (3, 6, 2)))
        chk('%s entries' % tag, [(e[1], e[2], e[3], e[4]) for e in es] == [('.LA', 1, 0, 2), ('.LB', 257, ws.index('18') - hdr(words) - ew * n, 1)])
        chk('%s roots' % tag, [int(words[root_index(words, ew, n, k)]) for k in (0, 1)] == [26, 34])
        w = drop_root(words, ew, n, es[0], 1)
        w2, ew2, n2 = read_maps(text(w))
        e2 = entries(w2, ew2, n2)
        chk('%s drop_root' % tag, e2[0][4] == 1 and e2[1][3] == es[1][3] - 1 and int(w2[2]) == int(words[2]) - 1
            and int(w2[root_index(w2, ew2, n2, e2[1][3])]) == 18)
    # NEG: the old reading (header 3, width 5 for any version but 2) misreads this v3 table
    old = [v3[3 + 5 * i:3 + 5 * (i + 1)] for i in range(2)]
    chk('NEG old reading misreads v3', old[0][0] != '.LA - scc_text_start' or old[1][0] != '.LB - scc_text_start')
    for bad in ('0', '4'):
        try:
            read_maps(text([bad] + v3[1:]))
            chk('NEG version %s refused' % bad, False)
        except SystemExit as e:
            chk('NEG version %s refused' % bad, 'is not 1, 2 or 3' in str(e))
    print('plantcheck selftest: %s' % ('PASS' if ok else 'FAIL'))
    return ok


def main():
    if len(sys.argv) >= 2 and sys.argv[1] == '--selftest':
        return 0 if selftest() else 1
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    scc = os.path.abspath(sys.argv[1])
    work = os.path.abspath(sys.argv[2] if len(sys.argv) > 2 else os.path.join(ROOT, '.lake', 'plantcheck'))
    os.makedirs(work, exist_ok=True)
    ok = True
    arch_of, path_of, base = {}, {}, {}
    for name, arch, src, cwd in UNITS:
        path = os.path.join(work, name + '.s')
        compile_unit(scc, arch, src, path, os.path.join(ROOT, cwd) if cwd else None)
        arch_of[name], path_of[name] = arch, path
        for c in SCRIPTS:
            rc, base[name, c] = run_check(SCRIPTS[c], arch, path)
            print('%s unplanted %s: exit %d %s' % (name, c, rc, 'ok' if rc == 0 else 'FAIL'))
            ok &= rc == 0
    for unit, pname, plant, c, want in PLANTS:
        lines = open(path_of[unit]).read().split('\n')
        new = plant(lines)
        if not new:
            print('%s %s: NOT PLANTED (no site)' % (unit, pname)); ok = False; continue
        path = os.path.join(work, '%s.%s.s' % (unit, re.sub(r'\W+', '_', pname)))
        open(path, 'w').write('\n'.join(new))
        rc, out = run_check(SCRIPTS[c], arch_of[unit], path)
        n, n0 = count(out, want), count(base[unit, c], want)
        hit = rc != 0 and n > n0
        print('%s %s: %s exit %d, %s %d (unplanted %d) %s' % (unit, pname, c, rc, want or 'words', n, n0,
                                                             'detected' if hit else 'NOT DETECTED'))
        ok &= hit
    print('plantcheck: %s' % ('PASS' if ok else 'FAIL'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
