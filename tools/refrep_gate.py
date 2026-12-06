#!/usr/bin/env python3
"""Seal gate for RefRep/RefBase: fail if any .lean file outside the API
file looks inside the sealed definitions. Usage: refrep_gate.py [root].
Flags, outside ALLOWED:
  * `unfold ... RefRep` / `delta RefRep` / `unfold_let`, `dsimp only [..RefRep..]`
  * any simp-family call (simp, simp_all, simpa, dsimp, simp?, norm_num, aesop
    with simp set) whose lemma list mentions RefRep/RefBase (or their equation
    lemmas `RefRep.eq_1`, `RefRep.eq_def`), and any `aesop` whose rule clauses
    (`(add simp RefRep)`, `(add unsafe unfold RefBase)`, ...) mention them,
  * `rw [RefRep]`, `rewrite [RefRep...]`, `erw`, `simp_rw`,
  * `attribute [-irreducible] RefRep`, `attribute [local semireducible]`,
    `unseal RefRep`, `with_unfolding_all`, `set_option allowUnsafeReducibility`,
  * `show`/`change` is NOT detectable syntactically (defeq under irreducible
    fails anyway once sealed, so the kernel/elaborator catches it).
Comments and string literals are stripped first."""
import os, re, sys

NAMES = r'(?:Scc\.Sem\.)?(?:RefRep|RefBase)(?:\.(?:_?eq_\w+|eq_def|eq_unfold|_unfold\w*|_def))?'
# Any mention of a generated equation/unfolding lemma, in any position (term or tactic).
EQLEM = re.compile(r'(?<![\w.])(?:Scc\.Sem\.)?(?:RefRep|RefBase)\.(?:_?eq_\w+|eq_def|eq_unfold|_unfold\w*|_def)(?![\w])')
ALLOWED = {os.path.join('Scc', 'Sem', 'Correct.lean')}
TACTIC = re.compile(r'\b(simp_all\??|simpa\??|simp\??|dsimp\??|simp_rw|norm_num|rw|rewrite|erw|rwa|unfold|delta|conv|grind|aesop)\b[^\n\[]*\[([^\]]*)\]', re.S)
UNFOLD = re.compile(r'\b(unfold|delta|unfold_let)\b([^\n]*)')
META = re.compile(r'(attribute\s*\[[^\]]*(?:-irreducible|semireducible|reducible)[^\]]*\][^\n]*' + NAMES + r')|\bunseal\b[^\n]*' + NAMES)
# Global escape hatches: flagged only in files that use the value
# representation at all (elsewhere they cannot reach RefRep).
GLOBAL = re.compile(r'\bwith_unfolding_all\b|allowUnsafeReducibility')
# aesop's rule clauses: `aesop (add ...) (add ...)`, possibly over several lines.
AESOP = re.compile(r'\baesop\??((?:\s*\((?:[^()]|\([^()]*\))*\))+)', re.S)
USES = re.compile(r'(?<![\w.])(?:Scc\.Sem\.)?(?:RefRep|RefBase|ValRep|ValRepT|LocRep|LocRepT|WordPlaceRep)(?![\w])')
NAME = re.compile(r'(?<![\w.])' + NAMES + r'(?![\w.])')

def strip(src):
    src = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), src, flags=re.S)
    src = re.sub(r'--[^\n]*', '', src)
    src = re.sub(r'"(?:\\.|[^"\\])*"', '""', src)
    return src

def scan(path, rel):
    bad = []
    src = strip(open(path, encoding='utf-8', errors='replace').read())
    uses = bool(USES.search(src))
    # simp sets may span lines: match on the whole text, report the start line
    for m in TACTIC.finditer(src):
        if NAME.search(m.group(2)):
            i = src.count('\n', 0, m.start()) + 1
            bad.append((rel, i, (m.group(1) + ' [' + ' '.join(m.group(2).split()) + ']')[:120]))
    for m in AESOP.finditer(src):
        if NAME.search(m.group(1)):
            i = src.count('\n', 0, m.start()) + 1
            bad.append((rel, i, ('aesop ' + ' '.join(m.group(1).split()))[:120]))
    for i, line in enumerate(src.split('\n'), 1):
        hit = None
        m = UNFOLD.search(line)
        if m and NAME.search(m.group(2)): hit = hit or (m.group(1) + m.group(2))
        if META.search(line): hit = hit or 'reducibility override'
        m = EQLEM.search(line)
        if m: hit = hit or ('equation lemma ' + m.group(0))
        if uses and GLOBAL.search(line): hit = hit or 'global unfolding override'
        if hit: bad.append((rel, i, hit.strip()[:120]))
    return bad

def main():
    root = sys.argv[1] if len(sys.argv) > 1 else '.'
    bad = []
    for top in ('Scc', 'Spike', 'WeakCore', 'Kraken'):
        for d, _, fs in os.walk(os.path.join(root, top)):
            if '.lake' in d: continue
            for f in fs:
                if not f.endswith('.lean'): continue
                p = os.path.join(d, f); rel = os.path.relpath(p, root)
                if rel in ALLOWED: continue
                bad += scan(p, rel)
    for rel, i, h in bad: print(f'{rel}:{i}: looks inside a sealed definition: {h}')
    print(f'refrep_gate: {len(bad)} violation(s)')
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
