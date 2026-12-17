#!/usr/bin/env python3
"""W-copy generator (untrusted tooling).

Usage: tools/r2/wgen.py ISA [OUTDIR]     (ISA: X64 or A64; OUTDIR default Spike/Lib/R2W/ISA)

For each module of the closed3 cone (tools/r2/cone_ISA.txt: the declarations, from
tools/r2/Deps{X,A}.lean, whose type names `Out.ofEmitted`), in import order, write
OUTDIR/<Mod>.lean: the module's cone declarations restated at `lowerAllW cfg p pr`
(Spike/Lib/Lower{X64,A64}/PostEm.lean) in namespace `<ns>.W`, importing the original
module. Hand overrides: tools/r2/overrides/ISA_<Mod>.py (exec'd on the text `t`).
DROP: declarations not restated (the pre-pass branch-target lemmas and the closed3 tops).
"""
import re,sys,os
W=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')+'/'
P=os.path.join(os.path.dirname(os.path.abspath(__file__)))+'/'
I=sys.argv[1]
OUT=sys.argv[2] if len(sys.argv)>2 else None
ns={'X64':'Spike.Lib.LowerX64','A64':'Spike.Lib.LowerA64'}[I]
PRT={'X64':'Option _root_.Program','A64':'_root_.Program'}[I]
em={'X64':'Scc.Lower.X64','A64':'Scc.Lower.A64'}[I]
decls=set(l.split()[2] for l in open(P+f'cone_{I}.txt') if l.startswith('T '))
cone=set(l.split()[1] for l in open(P+f'cone_{I}.txt') if l.startswith('T '))
def _imps(m):
    f=W+m.replace('.','/')+'.lean'
    return re.findall(r'^import\s+(\S+)',open(f).read(),re.M) if os.path.exists(f) else []
_memo={}
def _clos(m):
    if m in _memo: return _memo[m]
    r=set()
    for i in _imps(m):
        if i.startswith('Spike'): r.add(i); r|=_clos(i)
    _memo[m]=r; return r
order=sorted(cone,key=lambda m:(len(_clos(m)&cone),m))
N=len(order)
short=set(d.split('.')[-1] for d in decls if not re.match(r'lowerAll\?_ok_of_placeOK',d.split('.')[-1]))
DROP={'X64':{'closed3InW_at','closed3InW_atT','tgOkB_accepted3a','x64_scc_correctE_text_closed3'},
      'A64':{'tgOkB2_accepted3a','closed3InW_atT','closed3InW_at','a64_scc_correctE_text_closed3'}}[I]
rel=set(re.sub(r'^Spike\.Lib\.(LowerX64|LowerA64|X64\.Rt|A64\.Rt)\.','',d) for d in decls if not re.match(r'lowerAll\?_ok_of_placeOK',d.split('.')[-1]))
rel-=DROP
short-=DROP
KW=r'(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|instance|inductive|class)\s+'
def wmod(m): return f'Spike.Lib.R2W.{I}.'+m.split('.')[-1]
def clos(x,acc):
    f=W+x.replace('.','/')+'.lean'
    if not os.path.exists(f): return acc
    for i in re.findall(r'^import\s+(\S+)',open(f).read(),re.M):
        if i.startswith('Spike') and i not in acc: acc.add(i); clos(i,acc)
    return acc
out=[]
for m in order[:N]:
    t=open(W+m.replace('.','/')+'.lean').read()
    # split into chunks at top-level declaration starts (including preceding docstring)
    lines=t.split('\n'); chunks=[]; cur=[]; kind=[]
    i=0
    starts=[]
    for k,l in enumerate(lines):
        if re.match(KW,l) or re.match(r'^(namespace|end|section|open|variable|set_option|local notation|notation|attribute|#guard_msgs|/-- info|/--\s*$|/--|include|omit|universe|noncomputable section|-- )',l) is not None and not l.startswith(' '):
            starts.append(k)
    # Build declaration spans: a decl starts at a docstring '/--' directly followed (eventually) by KW line, or at KW line.
    keep=[True]*len(lines)
    k=0
    while k<len(lines):
        l=lines[k]
        mm=re.match(KW+r'(\S+)',l)
        if mm:
            name=mm.group(2)
            # find doc start
            s=k
            j=k-1
            if j>=0 and lines[j].rstrip().endswith('-/'):
                while j>=0 and not lines[j].lstrip().startswith('/--'): j-=1
                if j>=0: s=j
            while s-1>=0 and (lines[s-1].startswith('set_option') or lines[s-1].startswith('include') or lines[s-1].startswith('omit') or lines[s-1].startswith('open ')) and lines[s-1].rstrip().endswith(' in'): s-=1
            # end: next line at col 0 that is not blank/indented
            e=k+1
            while e<len(lines) and (lines[e].startswith(' ') or lines[e].strip()=='' or lines[e].startswith('\t')): e+=1
            incone = name in short or name in rel
            if not incone:
                for q in range(s,e): keep[q]=False
            k=e; continue
        if l.startswith('/-- info:') or l.startswith('#guard_msgs') or l.startswith('-/') and False:
            pass
        k+=1
    # drop #print axioms blocks for non-cone decls: remove '/-- info ...' + '#guard_msgs in ...' + '#print axioms X'
    t='\n'.join(l for l,kp in zip(lines,keep) if kp)
    def drop_axioms(mo):
        nm=re.sub(r'^Spike\.Lib\.(LowerX64|LowerA64|X64\.Rt|A64\.Rt)\.','',mo.group('n'))
        return mo.group(0) if nm in rel else ''
    t=re.sub(r"/--\s*\n?info: '(?P<n>[^']+)' depends on axioms:[^\n]*\n?-/\n#guard_msgs in\s*\n?#print axioms \S+\n?",drop_axioms,t)
    t=re.sub(r"/-- info: '(?P<n>[^']+)'[^\n]*-/\n#guard_msgs in #print axioms \S+\n?",drop_axioms,t)
    n0=len(re.findall(r'Out\.ofEmitted \('+re.escape(em)+r'\.lowerAll cfg p\)',t))
    t=re.sub(r'(Scc\.Cert\.PlaceOK\.[XA]64\.)?Out\.ofEmitted \('+re.escape(em)+r'\.lowerAll cfg p\)','Scc.Cert.PlaceOK.'+I+'.Out.ofEmitted (lowerAllW cfg p pr)',t)
    t=t.replace('lowerAll_place_ir cfg p sizes labelOffs','lowerAllW_place_ir cfg p pr sizes labelOffs') if I=='X64' else t.replace('lowerAll_place_ir cfg p','lowerAllW_place_ir cfg p pr')
    t=re.sub(r'\b(Spike\.Lib\.(?:LowerX64|LowerA64|X64\.Rt|A64\.Rt))\.(\w[\w\'?!]*)', lambda mo: (mo.group(1)+'.W.'+mo.group(2)) if (mo.group(1)+'.'+mo.group(2)) in decls else mo.group(0), t)
    t=re.sub(r'(?<![\w.])lowerAll\?_ok_of_placeOK(C|2)?\b','lowerAllW_ok',t)
    extra=sorted(wmod(x) for x in clos(m,set()) if x in cone)
    t=re.sub(r'^import .*\n','',t,flags=re.M)
    hdr=f'import {m}\nimport {ns}.PostEm\n'+''.join(f'import {x}\n' for x in extra)
    # put imports after the module docstring if it starts the file
    ovn=I+'_'+m.split('.')[-1]+'.py'
    gen=f'-- GENERATED by tools/r2/wgen.py from {m}: the declarations whose type names\n-- `Out.ofEmitted (lowerAll cfg p)`, restated at `lowerAllW cfg p pr`. Do not edit; regenerate.\n'
    if os.path.exists(P+'overrides/'+ovn): gen+=f'-- Hand override applied: tools/r2/overrides/{ovn}.\n'
    t=gen+hdr+t
    t=re.sub(r'^namespace (Spike\.Lib\.(?:LowerX64|LowerA64|X64\.Rt|A64\.Rt))$', lambda mo: f'namespace {mo.group(1)}.W\nopen {ns} (lowerAllW lowerAll?_ok_of_placeOKW lowerAllW_place_ir lowerAllW_ok)\nvariable {{pr : {PRT}}}', t, flags=re.M)
    t=re.sub(r'^end (Spike\.Lib\.(?:LowerX64|LowerA64|X64\.Rt|A64\.Rt))$', r'end \1.W', t, flags=re.M)
    t=re.sub(r"(#print axioms |info: ')(Spike\.Lib\.(?:LowerX64|LowerA64|X64\.Rt|A64\.Rt))\.(?!W\.)", r'\1\2.W.', t)
    ov=P+'overrides/'+I+'_'+m.split('.')[-1]+'.py'
    if os.path.exists(ov): exec(open(ov).read())
    dst=(OUT.rstrip('/')+'/'+m.split('.')[-1]+'.lean') if OUT else W+wmod(m).replace('.','/')+'.lean'
    os.makedirs(os.path.dirname(dst),exist_ok=True)
    open(dst,'w').write(t); out.append(wmod(m)); pass
print(' '.join(out))
