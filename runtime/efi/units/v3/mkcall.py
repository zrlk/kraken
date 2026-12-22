#!/usr/bin/env python3
"""mkcall.py: add domain-slot calls to an scc .s text's scc_rt_main, for the v3 test units (README.md).

The text's `.scc_kabi` count becomes 55, with routine words 24-54 added as `.quad 0` (filled at load), and a call
block goes into scc_rt_main after wc_main returns, in place of the exit status load before
`call scc_rt_exit_process`. The text padding before `.Lgw0:` becomes `.zero 65528 - (. - scc_text_start)`, so
the text stays 64 KiB. The new calls' return addresses have no GC map entry; these units are not run with
GC_VERIFY.
  --block 26     DomNew(h 0, strict 0, bytes 0) through routine word 26, then exit with its rax. Where slot 26 is
                 absent, the call is slot 26's fault.
  --block 27-26  DomNewHere(strict 0, bytes 0) through 27, then DomNew(its handle, 0, 0) through 26; exit status
                 (ok27 << 1) | ok26. Both routines run; as a v2 text in a DOMAINS image it exits 2:
                 27 returns a handle, 26 returns else for that child, and the K10 counts line shows new 1,
                 new-here 1. Where slot 26 is absent, the second call is slot 26's fault.
  --strip-dom    also removes the `.scc_dom` section (its 5 lines, which must end the text), so the unit names
                 no domain descriptor.
Deterministic; it refuses a text it does not recognise."""
import argparse
import re
import sys


def die(m):
    sys.exit('mkcall: ' + m)


BLOCKS = {
    '26': ['\t# mkcall --block 26: DomNew(0, 0, 0) through routine word 26',
           '\txorl %edi, %edi', '\txorl %esi, %esi', '\txorl %edx, %edx',
           '\tcall *scc_kabi_26(%rip)', '\tmovq %rax, %rdi'],
    '27-26': ['\t# mkcall --block 27-26: DomNewHere(0, 0) through 27, then DomNew(handle, 0, 0) through 26',
              '\txorl %edi, %edi', '\txorl %esi, %esi', '\tcall *scc_kabi_27(%rip)',
              '\tmovq %rax, SLOT', '\tmovq %rdx, %rdi', '\txorl %esi, %esi', '\txorl %edx, %edx',
              '\tcall *scc_kabi_26(%rip)', '\tmovq SLOT, %rdi', '\tshlq $1, %rdi', '\torq %rax, %rdi'],
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('src')
    ap.add_argument('dst')
    ap.add_argument('--block', choices=sorted(BLOCKS), required=True)
    ap.add_argument('--strip-dom', action='store_true')
    a = ap.parse_args()
    t = open(a.src).read()
    m = re.search(r'\n\tmovq (-\d+\(%rbp\)), %rdi\n\tcall scc_rt_exit_process\n', t)
    if not m or t.count('call scc_rt_exit_process') != 1:
        die('no single exit status load before call scc_rt_exit_process')
    block = '\n'.join(BLOCKS[a.block]).replace('SLOT', m.group(1))
    t = t[:m.start()] + '\n' + block + '\n\tcall scc_rt_exit_process\n' + t[m.end():]
    z = re.findall(r'\n\t\.zero \d+\n\.Lgw0:\n', t)
    if len(z) != 1:
        die('no single .zero before .Lgw0:')
    t = t.replace(z[0], '\n\t.zero 65528 - (. - scc_text_start)\n.Lgw0:\n')
    k = re.search(r'\nscc_kabi:\n\t\.quad (\d+)\n\t\.quad (\d+)\n', t)
    if not k:
        die('no scc_kabi header')
    n = int(k.group(2))
    if n >= 55:
        die('kabi count already %d' % n)
    last = '\nscc_kabi_%d:\n\t.quad 0\n' % (n - 1)
    if t.count(last) != 1:
        die('no scc_kabi_%d word' % (n - 1))
    t = t.replace(k.group(0), '\nscc_kabi:\n\t.quad %s\n\t.quad 55\n' % k.group(1))
    t = t.replace(last, last + ''.join('scc_kabi_%d:\n\t.quad 0\n' % i for i in range(n, 55)))
    if a.strip_dom:
        dom = re.search(r'\n\t\.section \.scc_dom,"",@progbits\n\t\.balign 8\n\t\.quad \d+\n\t\.quad \d+\n'
                        r'\t\.quad scc_dom_desc - scc_gc_desc\n?$', t)
        if not dom or t.count('.scc_dom,') != 1:
            die('no single .scc_dom section ending the text')
        t = t[:dom.start()] + '\n'
    open(a.dst, 'w').write(t)
    print('mkcall: %s -> %s: block %s, kabi %d -> 55%s' % (a.src, a.dst, a.block, n, ', .scc_dom removed' if a.strip_dom else ''))


main()
