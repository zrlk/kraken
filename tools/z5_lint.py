#!/usr/bin/env python3
"""z5_lint: the status of a checked writer must not be dropped.

A must-use function (tools/z5_mustuse.txt) returns a status: 0 when it wrote, nonzero when it
refused.  Its result must reach a branch condition, a `ret`, a `tail` argument or the argument
of a call, on every path through the block, through let-copies, tuples, `+` and the scalar
operations (`cvt`, `fop`, `fcmp`, `toInt`).  A status that ends a path without reaching one of
them is reported as `FILE:LINE: status of F dropped` and the exit status is 1.

The lint reads the elaborated core program that `scc --emit-w` writes (sce's `.w` text: one
operation per `let`, tuples as nested pairs), so implicit arguments and nested calls are
already explicit.  Each finding is mapped back to the `.u` source: the file that defines the
block, and the line of the k-th call of F in that block's source (k the call's rank among the
block's calls of F in the core text).  This is an untrusted check: it only refuses.

Usage:
  tools/z5_lint.py [--scc SCC] [--mustuse FILE] [-I DIR]... PROG.u...
  tools/z5_lint.py [--scc SCC] [--mustuse FILE] --wifi
      every wifi/*/test_*.u, with wifi/run_tests.sh's import path (its own directory,
      wifi/crypto, wifi/frame); every non-test wifi block is reached from one of them
  tools/z5_lint.py [--mustuse FILE] --core PROG.w [-I DIR]... [--src PROG.u]
      lint an existing core text (no scc run)

SCC defaults to $SCC, else .lake/build/bin/scc.  The list file has one entry per line:
`F` (the whole result is the status) or `F.K` (component K, from 0, of a tuple result), then
optionally `# path:line`.  Exit status: 0 no finding, 1 findings, 2 usage or scc error.
"""
import glob
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KEYWORDS = {'let', 'if', 'then', 'else', 'ret', 'tail', 'iflt', 'as', 'cvt', 'fop', 'fop1',
            'fcmp', 'toInt', 'load', 'store', 'publish', 'xchg', 'nameI', 'U8', 'U16', 'U32',
            'U64', 'Int', 'Unit'}
TOK = re.compile(r"«[^»]*»|[A-Za-z_][\w']*")


def die(msg):
    print('z5_lint: ' + msg, file=sys.stderr)
    sys.exit(2)


def read_mustuse(path):
    """{F: component or None}."""
    mu = {}
    for ln in open(path):
        ln = ln.split('#', 1)[0].strip()
        if not ln:
            continue
        m = re.fullmatch(r'(\w+)(?:\.(\d+))?', ln)
        if not m:
            die('%s: bad entry %r' % (path, ln))
        mu[m.group(1)] = int(m.group(2)) if m.group(2) is not None else None
    return mu


# ---- taints: a set of status origins, or a pair of taints (a tuple value) ----

def flat(t):
    if isinstance(t, tuple):
        return flat(t[0]) | flat(t[1])
    return t


def fst(t):
    return t[0] if isinstance(t, tuple) else t


def snd(t):
    return t[1] if isinstance(t, tuple) else t


def split_top(s, sep):
    """Split s at top-level occurrences of sep (outside () {} [])."""
    out, depth, cur = [], 0, ''
    i = 0
    while i < len(s):
        c = s[i]
        if c in '([{':
            depth += 1
        elif c in ')]}':
            depth -= 1
        if depth == 0 and s.startswith(sep, i):
            out.append(cur)
            cur = ''
            i += len(sep)
            continue
        cur += c
        i += 1
    out.append(cur)
    return [x.strip() for x in out]


def arity(ty):
    return len(split_top(ty, '*'))


def component_taint(o, k, n):
    """Taint of an n-tuple result (right-nested pairs) whose component k carries origin o."""
    def build(j):
        if j == n - 1:
            return {o} if j == k else set()
        return ({o} if j == k else set(), build(j + 1))
    return build(0)


# ---- parsing the core text into blocks of statements ----

class Def:
    def __init__(self, name, ret_ty, lines, start):
        self.name, self.ret_ty, self.lines, self.start = name, ret_ty, lines, start


def parse_defs(text):
    defs, cur = [], None
    for i, ln in enumerate(text.split('\n')):
        if ln.startswith('def '):
            m = re.match(r'def (\w+)', ln)
            head = ln.rstrip()
            assert head.endswith('=')
            # the return type: after the parameter list's closing parenthesis
            depth, j = 0, len('def ')
            while j < len(head):
                if head[j] == '(':
                    depth += 1
                elif head[j] == ')':
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            ret_ty = head[j + 1:-1].strip().lstrip(':').strip()
            cur = Def(m.group(1), ret_ty, [], i + 1)
            defs.append(cur)
        elif cur is not None and ln.strip() and not ln.lstrip().startswith('--'):
            cur.lines.append((len(ln) - len(ln.lstrip()), ln.strip()))
    return defs


def parse_block(lines, i, ind):
    """Statements at indentation ind from lines[i]; returns (stmts, next i)."""
    out = []
    while i < len(lines) and lines[i][0] == ind:
        s = lines[i][1]
        m = re.fullmatch(r'(?:else )?(if|iflt) (.*) then', s)
        if m and not s.startswith('else'):
            node, i = parse_if(lines, i, ind)
            out.append(node)
            continue
        if s == 'else' or s.startswith('else '):
            break
        out.append(('stmt', s))
        i += 1
    return out, i


def parse_if(lines, i, ind):
    s = lines[i][1]
    if s.startswith('else '):
        s = s[len('else '):]
    m = re.fullmatch(r'(if|iflt) (.*) then', s)
    cond = m.group(2)
    if m.group(1) == 'iflt':
        cond = cond.split(' as ')[0]
    i += 1
    then_b, i = parse_block(lines, i, lines[i][0]) if i < len(lines) and lines[i][0] > ind else ([], i)
    else_b = []
    if i < len(lines) and lines[i][0] == ind:
        s2 = lines[i][1]
        if s2 == 'else':
            i += 1
            if i < len(lines) and lines[i][0] > ind:
                else_b, i = parse_block(lines, i, lines[i][0])
        elif s2.startswith('else if ') or s2.startswith('else iflt '):
            node, i = parse_if(lines, i, ind)
            else_b = [node]
    return ('if', cond, then_b, else_b), i


# ---- the analysis ----

class Lint:
    def __init__(self, mustuse):
        self.mustuse = mustuse
        self.findings = set()   # (def, F, k)

    def vars_of(self, s):
        return [t for t in TOK.findall(s) if t not in KEYWORDS]

    def run_def(self, d, arities):
        body, _ = parse_block(d.lines, 0, d.lines[0][0]) if d.lines else ([], 0)
        self.d, self.arities = d, arities
        self.rank = {}
        self.number(body, {})
        self.walk(body, {}, set())

    def number(self, stmts, count):
        """Rank each must-use call among its block's calls of the same function, in text order."""
        for st in stmts:
            if st[0] == 'if':
                self.number(st[2], count)
                self.number(st[3], count)
                continue
            m = re.fullmatch(r'let .+? = (\w+)(?:\{[^}]*\})?\(.*\)', st[1])
            if m and m.group(1) in self.mustuse:
                f = m.group(1)
                self.rank[id(st)] = (self.d.name, f, count.get(f, 0))
                count[f] = count.get(f, 0) + 1

    def taint_of(self, env, a):
        a = a.strip()
        if a in env:
            return env[a]
        return set()

    def walk(self, stmts, env, pending):
        env = dict(env)
        pending = set(pending)
        for idx, st in enumerate(stmts):
            if st[0] == 'if':
                _, cond, tb, eb = st
                for v in self.vars_of(cond):
                    pending -= flat(env.get(v, set()))
                rest = stmts[idx + 1:]
                self.walk(tb + rest, env, pending)
                self.walk(eb + rest, env, pending)
                return
            s = st[1]
            key = id(st)
            if s.startswith('ret ') or s.startswith('tail '):
                for v in self.vars_of(s.split(' ', 1)[1]):
                    pending -= flat(env.get(v, set()))
                self.report(pending)
                return
            m = re.fullmatch(r'let (.+?) = (.*)', s)
            if not m:
                die('%s: cannot read %r' % (self.d.name, s))
            lhs, rhs = m.group(1), m.group(2)
            t = self.eval_rhs(rhs, env, pending, st)
            if lhs.startswith('('):
                parts = split_top(lhs[1:-1], ',')
                cur = t
                for j, p in enumerate(parts):
                    if j == len(parts) - 1:
                        env[p] = cur
                    else:
                        env[p] = fst(cur)
                        cur = snd(cur)
            else:
                env[lhs] = t
        self.report(pending)

    def eval_rhs(self, rhs, env, pending, st):
        call = re.fullmatch(r'(\w+)(\{[^}]*\})?\((.*)\)', rhs)
        if call and rhs.startswith('('):
            call = None
        if rhs.startswith('('):
            if rhs == '()':
                return set()
            parts = split_top(rhs[1:-1], ',')
            ts = [self.taint_of(env, p) for p in parts]
            t = ts[-1]
            for x in reversed(ts[:-1]):
                t = (x, t)
            return t
        if call:
            f = call.group(1)
            for v in self.vars_of(call.group(3)):
                pending.difference_update(flat(env.get(v, set())))
            if f in self.mustuse:
                o = self.rank[id(st)]
                pending.add(o)
                k = self.mustuse[f]
                if k is None:
                    return {o}
                return component_taint(o, k, self.arities.get(f, k + 1))
            return set()
        if re.fullmatch(r"«[^»]*»|[A-Za-z_][\w']*", rhs) and rhs not in KEYWORDS:
            return env.get(rhs, set())          # a let-copy keeps the shape
        if re.fullmatch(r'\S+ \+ \S+', rhs) or re.match(r'(cvt|fop|fop1|fcmp|toInt) ', rhs):
            t = set()
            for v in self.vars_of(rhs):
                t = t | flat(env.get(v, set()))
            return t
        # anything else (store, xchg, load, publish, nameI, newBuf, ...) consumes its operands
        for v in self.vars_of(rhs):
            pending.difference_update(flat(env.get(v, set())))
        return set()

    def report(self, pending):
        self.findings |= pending


def lint_core(text, mustuse):
    defs = parse_defs(text)
    arities = {d.name: arity(d.ret_ty) for d in defs}
    L = Lint(mustuse)
    for d in defs:
        L.run_def(d, arities)
    return defs, L.findings


# ---- mapping back to the .u sources ----

def strip_comment(ln):
    return ln.split('--', 1)[0]


def source_defs(path):
    """{name: (first line, [source lines of the block])}."""
    out, cur = {}, None
    lines = open(path).read().split('\n')
    for i, ln in enumerate(lines):
        m = re.match(r'(?:pub )?def (\w+)', ln)
        if m:
            cur = m.group(1)
            out[cur] = (i + 1, [])
        if cur is not None:
            out[cur][1].append((i + 1, ln))
    return out


def locate(prog, incdirs, name, f, k):
    cands = [prog] if prog else []
    for d in incdirs:
        cands += sorted(p for p in glob.glob(os.path.join(d, '*.u'))
                        if not os.path.basename(p).startswith('test_'))
    seen = []
    for p in cands:
        if p in seen:
            continue
        seen.append(p)
        sd = source_defs(p)
        if name not in sd:
            continue
        start, body = sd[name]
        hits = []
        for ln_no, ln in body:
            for _ in re.finditer(r'(?<![\w.])%s\s*(?:\{[^}]*\})?\s*\(' % re.escape(f),
                                 strip_comment(ln)):
                hits.append(ln_no)
        if k < len(hits):
            return '%s:%d' % (os.path.relpath(p, ROOT) if os.path.isabs(p) else p, hits[k])
        return '%s:%d' % (p, start)
    return '%s (block %s)' % (prog or '?', name)


def emit_core(scc, incdirs, prog, outdir):
    w = os.path.join(outdir, os.path.basename(prog)[:-2] + '.w')
    args = [scc, '--check-only', '--emit-w', w]
    for d in incdirs:
        args += ['-I', d]
    r = subprocess.run(args + [prog], capture_output=True, text=True)
    if r.returncode != 0 or not os.path.exists(w):
        die('scc failed on %s (rc %d): %s' % (prog, r.returncode, (r.stdout + r.stderr)[:400]))
    return open(w).read()


def main(argv):
    scc = os.environ.get('SCC', os.path.join(ROOT, '.lake/build/bin/scc'))
    mufile = os.path.join(ROOT, 'tools/z5_mustuse.txt')
    incs, progs, core, src, wifi = [], [], None, None, False
    i = 0
    while i < len(argv):
        a = argv[i]
        if a in ('--scc', '--mustuse', '-I', '--core', '--src') and i + 1 < len(argv):
            v = argv[i + 1]
            if a == '--scc':
                scc = v
            elif a == '--mustuse':
                mufile = v
            elif a == '-I':
                incs.append(v)
            elif a == '--core':
                core = v
            else:
                src = v
            i += 2
            continue
        if a == '--wifi':
            wifi = True
        elif a in ('-h', '--help'):
            print(__doc__)
            return 0
        elif a.startswith('-'):
            die('unknown option %s' % a)
        else:
            progs.append(a)
        i += 1
    mustuse = read_mustuse(mufile)
    jobs = []  # (prog, incdirs, core text)
    if core:
        jobs.append((src, incs, open(core).read()))
    else:
        if wifi:
            os.chdir(ROOT)
            for t in sorted(glob.glob('wifi/*/test_*.u')):
                progs.append(t)
        if not progs:
            die('no program (see --help)')
        if not (os.path.isfile(scc) and os.access(scc, os.X_OK)):
            die('scc not found at %s (set SCC)' % scc)
        with tempfile.TemporaryDirectory(prefix='z5_lint.') as tmp:
            for p in progs:
                # wifi/run_tests.sh's import path unless -I is given
                dirs = incs or [os.path.dirname(p) or '.', 'wifi/crypto', 'wifi/frame']
                jobs.append((p, dirs, emit_core(scc, dirs, p, tmp)))
    out = set()
    nblocks = 0
    for prog, dirs, text in jobs:
        defs, finds = lint_core(text, mustuse)
        nblocks += len(defs)
        for (name, f, k) in finds:
            out.add((locate(prog, dirs, name, f, k), f))
    def key(x):
        m = re.match(r'(.*):(\d+)$', x[0])
        return (m.group(1), int(m.group(2)), x[1]) if m else (x[0], 0, x[1])
    for loc, f in sorted(out, key=key):
        print('%s: status of %s dropped' % (loc, f))
    print('z5_lint: %d program(s), %d block(s) read, %d finding(s)'
          % (len(jobs), nblocks, len(out)), file=sys.stderr)
    return 1 if out else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
