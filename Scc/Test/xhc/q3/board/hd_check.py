#!/usr/bin/env python3
# hidDesc row checker (bu4d row of qemu_bu56.sh). Usage: hd_check.py MODE OUT [BASE_OUT]
#  MODE pos: every hidgo port has hdlen/hdesc/hdsum before its hidgo; bytes == QEMU 11.0.5 dev-hid.c descriptor
#            for that protocol (1 kbd, 2 mouse); padding 0; hdsum == ckSum; no hdlen for a port without hidgo.
#  MODE neg: at least one hidgo-port's descriptor bytes differ from QEMU's, or the port ended in a perr.
#  MODE k0:  no hdlen/hdesc/hdsum line, and OUT == BASE_OUT line for line.
import re, sys
QD = {1: bytes.fromhex('05010906a10175019508050719e029e715002501810295017508810195057501050819012905910295017503910195067508150025ff0507190029ff8100c0'),
      2: bytes.fromhex('05010902a1010901a1000509190129051500250195057501810295017503810105010930093109381581257f750895038106c0c0')}
mode, out = sys.argv[1], open(sys.argv[2]).read().splitlines()
bad, info = [], []
if mode == 'k0':
    base = open(sys.argv[3]).read().splitlines()
    if any(re.match(r'^hd(len|esc|sum) ', l) for l in out): bad.append('hd* line with knob 0')
    if out != base:
        import difflib
        bad.append('out differs from base: ' + ' | '.join(list(difflib.unified_diff(base, out, lineterm='', n=0))[2:8]))
    info.append('%d lines, identical to base' % len(out) if out == base else '')
else:
    i, ports = 0, {}
    while i < len(out):
        m = re.match(r'^hdlen ([0-9a-f]{2})([0-9a-f]{2})([0-9a-f]{4})$', out[i])
        if m:
            pn, inum, l = int(m.group(1), 16), int(m.group(2), 16), int(m.group(3), 16)
            nd = (l + 3) >> 2; nl = (nd + 1) >> 1
            hx = out[i + 1:i + 1 + nl]; dw = []
            for h in hx:
                mm = re.match(r'^hdesc ([0-9a-f]{8})([0-9a-f]{8})$', h)
                if not mm:
                    (bad if mode == 'pos' else info).append('port %d: hdesc lines missing or cut (%r)' % (pn, h)); break
                dw += [int(mm.group(1), 16), int(mm.group(2), 16)]
            dw = dw[:nd]
            data = b''.join(x.to_bytes(4, 'little') for x in dw)
            s1 = s2 = 0
            for x in dw: s1 = (s1 + x) & 0xffffffff; s2 = (s2 + s1) & 0xffffffff
            sl = out[i + 1 + nl] if i + 1 + nl < len(out) else ''
            sumok = sl == 'hdsum %08x%08x' % (s1, s2)
            ports[pn] = dict(inum=inum, l=l, data=data, sumok=sumok, at=i)
            i += 1 + nl
        else:
            i += 1
    hg = {}
    for k, l in enumerate(out):
        m = re.match(r'^hidgo ([0-9a-f]{2})([0-9a-f]{2})$', l)
        if m: hg[int(m.group(1), 16)] = (int(m.group(2), 16), k)
    perr = {int(x[:2], 16) for x in re.findall(r'^perr ([0-9a-f]{4})$', '\n'.join(out), re.M)}
    diff = False
    for pn in sorted(set(hg) | set(ports)):
        p = ports.get(pn); g = hg.get(pn)
        if g is None: (bad if mode == 'pos' else info).append('port %d: hdlen but no hidgo' % pn); diff = True; continue
        if p is None:
            if pn in perr: info.append('port %d: no hdlen, perr' % pn); diff = True
            else: bad.append('port %d: hidgo without hdlen' % pn)
            continue
        w = QD.get(g[0], b'')
        eq = p['l'] == len(w) and p['data'][:p['l']] == w and not any(p['data'][p['l']:])
        info.append('port %d proto %d inum %d len %d %s hdsum %s, hdlen before hidgo %s' % (
            pn, g[0], p['inum'], p['l'], 'bytes == QEMU' if eq else 'bytes DIFFER', 'ok' if p['sumok'] else 'BAD', p['at'] < g[1]))
        if mode == 'pos':
            if not eq: bad.append('port %d: descriptor != QEMU %s' % (pn, p['data'][:p['l']].hex()))
            if not p['sumok']: bad.append('port %d: hdsum' % pn)
            if not p['at'] < g[1]: bad.append('port %d: hdlen after hidgo' % pn)
        elif not eq: diff = True
    for pn in perr: info.append('perr on port %d' % pn); diff = True
    if mode == 'pos' and len(hg) < 2: bad.append('fewer than 2 hidgo ports: %s' % sorted(hg))
    if mode == 'neg' and not diff: bad.append('NEG: every descriptor equals QEMU')
for x in info:
    if x: print(x)
for x in bad: print('FAIL: ' + x)
print('HDCHECK %s: %s' % (mode, 'PASS' if not bad else 'FAIL'))
sys.exit(1 if bad else 0)
