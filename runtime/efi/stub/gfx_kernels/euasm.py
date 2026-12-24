#!/usr/bin/env python3
"""euasm: assembler for the Gen12 EU subset gfxdev models (tools/gfxdev).

Our own syntax, one instruction per line, ';' starts a comment:

    [nomask] OP.N DST, SRC0[, SRC1[, SRC2]] [@K] [$N | $N.dst | $N.src] [eot]
    [nomask] send.N sfid=S dst=R src0=R mlen=M [rlen=L] [src1=R exlen=E]
                    desc=D [exdesc=X] [@K] [$N] [eot]
    sync.nop [$N.dst | $N.src | @K]

Registers: gN (GRF N), gN+B (byte offset B), accN, null. Each register
operand has a type suffix (:ub :uw :ud :b :w :d :f) and a region:
<V,W,H> on one- and two-source sources, <V,H> on three-source sources 0
and 1, <H> on destinations and three-source source 2. Immediates: #VALUE:TYPE.
desc gives message descriptor bits 19:0; the assembler adds mlen (28:25)
and rlen (24:20).

Field positions: Intel TGL PRM Vol 2d EU_INSTRUCTION_BASIC_ONE_SRC,
_TWO_SRC, _THREE_SRC, _SEND, _SYNC; encodings: Vol 2b RegDataType,
ImmDataType, TernaryDataType, HorzStride, VertStride, TernaryVertStride,
Width, ExecSize, SFID; SWSB: Vol 2d SWSB.

Usage: euasm.py OUT.h NAME=FILE.eus ...  writes one C array per kernel,
eu_kernel_NAME[][4], 16 bytes per instruction.

SPDX-License-Identifier: MIT
"""
import re
import sys

OPS = {'mov': (0x61, 1), 'shl': (0x69, 2), 'mad': (0x5B, 3), 'send': (0x31, 's'),
       'sendc': (0x32, 's'), 'sync': (0x01, 'y')}
REG_TYPE = {'ub': 0, 'uw': 1, 'ud': 2, 'b': 4, 'w': 5, 'd': 6, 'f': 10}
IMM_TYPE = {'uw': 1, 'ud': 2, 'w': 5, 'd': 6, 'f': 10}
TERN_FLOAT = {'f': 2}  # 111b is Reserved for float (Vol 2b TernaryDataType)
HSTRIDE = {0: 0, 1: 1, 2: 2, 4: 3}
VSTRIDE = {0: 0, 1: 1, 2: 2, 4: 3, 8: 4, 16: 5, 32: 6}
TERN_VSTRIDE = {0: 0, 1: 1, 4: 2, 8: 3}
WIDTH = {1: 0, 2: 1, 4: 2, 8: 3, 16: 4}
EXEC = {1: 0, 2: 1, 4: 2, 8: 3, 16: 4, 32: 5}
ARF_ACC = 0x20


class Error(Exception):
    pass


class Inst:
    """A 128-bit instruction under construction."""

    def __init__(self):
        self.v = 0
        self.used = 0

    def put(self, hi, lo, val):
        mask = (1 << (hi - lo + 1)) - 1
        if val & ~mask:
            raise Error('value 0x%x does not fit bits %d:%d' % (val, hi, lo))
        if self.used & (mask << lo):
            raise Error('bits %d:%d set twice' % (hi, lo))
        self.used |= mask << lo
        self.v |= val << lo

    def words(self):
        return [(self.v >> (32 * i)) & 0xffffffff for i in range(4)]


def lookup(table, key, what):
    if key not in table:
        raise Error('%s %r not allowed' % (what, key))
    return table[key]


def parse_reg(text):
    """Returns (file, regnum, byte offset): file 1 GRF, 0 ARF."""
    m = re.fullmatch(r'g(\d+)(?:\+(\d+))?', text)
    if m:
        return 1, int(m.group(1)), int(m.group(2) or 0)
    m = re.fullmatch(r'acc(\d)', text)
    if m:
        return 0, ARF_ACC | int(m.group(1)), 0
    if text == 'null':
        return 0, 0, 0
    raise Error('bad register %r' % text)


def parse_operand(text):
    """Returns a dict: imm/value/type, or file/reg/sub/type/region."""
    m = re.fullmatch(r'#(-?(?:0x[0-9a-fA-F]+|\d+)):(\w+)', text)
    if m:
        return {'imm': True, 'value': int(m.group(1), 0) & 0xffffffff, 'type': m.group(2)}
    m = re.fullmatch(r'([\w+]+):(\w+)(?:<([\d,]+)>)?', text)
    if not m:
        raise Error('bad operand %r' % text)
    f, r, s = parse_reg(m.group(1))
    region = [int(x) for x in m.group(3).split(',')] if m.group(3) else None
    return {'imm': False, 'file': f, 'reg': r, 'sub': s, 'type': m.group(2), 'region': region}


def direct(o):
    """DirectOperand: 13:6 RegNum, 5:1 SubRegNum (bytes), 0 RegFile."""
    if o['sub'] > 31:
        raise Error('byte offset %d beyond the register' % o['sub'])
    return o['reg'] << 6 | o['sub'] << 1 | o['file']


def swsb(words, is_send):
    """SWSB byte from @K and $N annotations (Vol 2d SWSB)."""
    dist, sb, mode = 0, None, None
    for w in words:
        m = re.fullmatch(r'@(\d)', w)
        if m:
            dist = int(m.group(1))
            continue
        m = re.fullmatch(r'\$(\d+)(?:\.(dst|src))?', w)
        if not m:
            raise Error('bad annotation %r' % w)
        sb, mode = int(m.group(1)), m.group(2) or 'set'
    if sb is None:
        return dist
    if sb > 15 or dist > 7:
        raise Error('SBID or distance out of range')
    if dist:
        if mode != ('set' if is_send else 'dst'):
            raise Error('@K with $N means $N set on a send, $N.dst otherwise')
        return 0x80 | dist << 4 | sb
    if mode == 'set' and not is_send:
        raise Error('only a send sets an SBID')
    return {'dst': 0x20, 'src': 0x30, 'set': 0x40}[mode] | sb


def header(inst, op, n, nomask, sw):
    inst.put(6, 0, op)
    inst.put(15, 8, sw)
    inst.put(18, 16, lookup(EXEC, n, 'execution size'))
    inst.put(31, 31, 1 if nomask else 0)


def basic_src(inst, o, opnd_lo, hs_lo, w_lo, vs_lo):
    if o['region'] is None or len(o['region']) != 3:
        raise Error('source needs <V,W,H>')
    v, w, h = o['region']
    inst.put(opnd_lo + 13, opnd_lo, direct(o))
    inst.put(hs_lo + 1, hs_lo, lookup(HSTRIDE, h, 'horizontal stride'))
    inst.put(w_lo + 2, w_lo, lookup(WIDTH, w, 'width'))
    inst.put(vs_lo + 3, vs_lo, lookup(VSTRIDE, v, 'vertical stride'))


def dst_basic(inst, d):
    h = (d['region'] or [1])[0]
    inst.put(39, 36, lookup(REG_TYPE, d['type'], 'type'))
    inst.put(49, 48, lookup(HSTRIDE, h, 'destination stride'))
    inst.put(63, 50, direct(d))


def enc_basic(inst, nsrc, d, srcs):
    dst_basic(inst, d)
    s0 = srcs[0]
    if s0['imm']:
        if nsrc != 1:
            raise Error('immediate source 0 only on one-source instructions')
        inst.put(46, 46, 1)
        inst.put(43, 40, lookup(IMM_TYPE, s0['type'], 'immediate type'))
        inst.put(127, 96, s0['value'])
    else:
        inst.put(43, 40, lookup(REG_TYPE, s0['type'], 'type'))
        basic_src(inst, s0, 66, 64, 81, 84)
    if nsrc == 1:
        return
    s1 = srcs[1]
    if s1['imm']:
        inst.put(47, 47, 1)
        inst.put(91, 88, lookup(IMM_TYPE, s1['type'], 'immediate type'))
        inst.put(127, 96, s1['value'])
    else:
        inst.put(91, 88, lookup(REG_TYPE, s1['type'], 'type'))
        basic_src(inst, s1, 98, 96, 113, 116)


def enc_ternary(inst, d, srcs):
    """Float three-source form (ExecDataType 1)."""
    inst.put(39, 39, 1)
    inst.put(38, 36, lookup(TERN_FLOAT, d['type'], 'three-source type'))
    inst.put(48, 48, {1: 0, 2: 1}[(d['region'] or [1])[0]])
    inst.put(63, 50, direct(d))
    type_bits = [(42, 40), (90, 88), (82, 80)]
    opnd_bits = [(79, 66), (111, 98), (127, 114)]
    hs_bits = [(65, 64), (97, 96), (113, 112)]
    vs_bits = [((43, 43), (35, 35)), ((91, 91), (83, 83))]
    for i, s in enumerate(srcs):
        if s['imm']:
            raise Error('three-source immediates are not supported')
        region = s['region'] or []
        if len(region) != (2 if i < 2 else 1):
            raise Error('three-source source %d needs %s' % (i, '<V,H>' if i < 2 else '<H>'))
        inst.put(*type_bits[i], lookup(TERN_FLOAT, s['type'], 'three-source type'))
        inst.put(*opnd_bits[i], direct(s))
        inst.put(*hs_bits[i], lookup(HSTRIDE, region[-1], 'horizontal stride'))
        if i < 2:
            vs = lookup(TERN_VSTRIDE, region[0], 'three-source vertical stride')
            inst.put(*vs_bits[i][0], vs >> 1)
            inst.put(*vs_bits[i][1], vs & 1)


def enc_send(inst, kv, flags):
    dfile, dreg, dsub = parse_reg(kv.get('dst', 'null'))
    f0, r0, _ = parse_reg(kv['src0'])
    f1, r1, _ = parse_reg(kv.get('src1', 'null'))
    mlen, rlen, exlen = int(kv['mlen']), int(kv.get('rlen', 0)), int(kv.get('exlen', 0))
    desc, exdesc = int(kv['desc'], 0), int(kv.get('exdesc', '0'), 0)
    if desc >> 20 or exdesc & 0x7ff or dsub:
        raise Error('desc is bits 19:0; exdesc bits 10:0 are not encodable here')
    inst.put(34, 34, 1 if 'eot' in flags else 0)
    inst.put(50, 50, dfile)
    inst.put(55, 51, rlen)
    inst.put(63, 56, dreg)
    inst.put(66, 66, f0)
    inst.put(70, 67, mlen)
    inst.put(79, 72, r0)
    inst.put(91, 81, desc & 0x7ff)
    inst.put(95, 92, int(kv['sfid'], 0))
    inst.put(98, 98, f1)
    inst.put(103, 99, exlen)
    inst.put(111, 104, r1)
    inst.put(121, 113, (desc >> 11) & 0x1ff)
    inst.put(47, 35, (exdesc >> 11) & 0x1fff)
    inst.put(65, 64, (exdesc >> 24) & 3)
    inst.put(97, 96, (exdesc >> 26) & 3)
    inst.put(127, 124, exdesc >> 28)


def assemble_line(line):
    words = re.sub(r',(?![^<]*>)', ' ', line).split()     # commas outside <...>
    nomask = words[0] == 'nomask'
    if nomask:
        words = words[1:]
    m = re.fullmatch(r'(\w+)\.(\w+)', words[0])
    if not m:
        raise Error('expected OP.N, got %r' % words[0])
    name, size = m.group(1), m.group(2)
    if name not in OPS:
        raise Error('unknown instruction %r' % name)
    op, kind = OPS[name]
    rest = words[1:]
    notes = [w for w in rest if w[0] in '@$']
    flags = [w for w in rest if w == 'eot']
    args = [w for w in rest if w[0] not in '@$' and w != 'eot']
    inst = Inst()
    if kind == 'y':
        if size != 'nop' or args:
            raise Error('only sync.nop is supported')
        header(inst, op, 1, nomask, swsb(notes, False))
        inst.put(49, 48, 1)     # Dst.HorzStride 01b, its only legal value (Vol 2d)
        return inst.words()
    header(inst, op, int(size), nomask, swsb(notes, kind == 's'))
    if kind == 's':
        enc_send(inst, dict(a.split('=', 1) for a in args), flags)
        return inst.words()
    if flags:
        raise Error('eot only on send')
    ops = [parse_operand(a) for a in args]
    if len(ops) != kind + 1:
        raise Error('%s takes %d sources' % (name, kind))
    if kind == 3:
        enc_ternary(inst, ops[0], ops[1:])
    else:
        enc_basic(inst, kind, ops[0], ops[1:])
    return inst.words()


def assemble(path):
    out = []
    for n, raw in enumerate(open(path), 1):
        line = raw.split(';', 1)[0].strip()
        if not line:
            continue
        try:
            out.append((assemble_line(line), line))
        except (Error, KeyError, ValueError) as e:
            sys.exit('%s:%d: %s' % (path, n, e))
    return out


def main(argv):
    lines = ['/* Generated by kernels/euasm.py; do not edit. */', '#include <stdint.h>', '']
    for spec in argv[2:]:
        name, path = spec.split('=', 1)
        lines.append('static const uint32_t eu_kernel_%s[][4] = {' % name)
        for words, src in assemble(path):
            lines.append('    { %s },  /* %s */' % (', '.join('0x%08x' % w for w in words),
                                                   src.replace('*/', '* /')))
        lines += ['};', '']
    with open(argv[1], 'w') as f:
        f.write('\n'.join(lines))


if __name__ == '__main__':
    main(sys.argv)
