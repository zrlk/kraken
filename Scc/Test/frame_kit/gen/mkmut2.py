# Writes the mutant sources the kit ships: the g1 cas-program mutants (as v1) and the
# Scc/Test/storm mutants (S: entries) with their unmutated baselines, composed as
# Scc/Test/g1/mutants.py composes them.  Prints kind<TAB>name<TAB>expected statuses.
import sys
MP=sys.argv[1]; W=sys.argv[2]; G=MP.rsplit('/',1)[0]+'/'
src=open(MP).read()
body=src[src.index('M=['):src.index('\nonly=')]
ns={}; exec(body,ns); M=ns['M']
def compose(p):
  if not p.startswith("S:"): return open(G+p+'.w').read()
  v,life,shape,size=(p.split(":")+["",""])[1:5]; S=G+"../storm/"
  un={"":65536,"fit":(4194304-48)//4,"over":(4194304-48)//4+1}[size]
  cfg="".join(f"def {n}(u : Unit) : U64 =\n  let x = cvt U64 {x}\n  ret x\n\n"
              for n,x in [("cfgThreads",4),("cfgUnits",un),("cfgTotal",4*un),("cfgLive",30),("cfgLife",life),
                          ("cfgShape",shape),("cfgEpochs",8),("cfgWalkEvery",4096),("cfgWalkLen",64),("cfgLargeMax",4096 if size=="" else 65536)])
  fs=["common.w"]+(["live.w"] if v in ("v2_live","v2x_shared") else [])+[v+".w"]
  return cfg+"".join(open(S+f).read() for f in fs)
CAS=('g1_casidx','g1_mbox','g1_rewire','g1_ring')
for p in sorted({m[0] for m in M if m[0].startswith("S:")}):
  name='sbase_'+p[2:].replace(':','_'); open(f'{W}/{name}.w','w').write(compose(p))
  print(f"mutbase\t{name}\t{101 if p.endswith(':over') else 0}")
for n,(p,o,nw,code) in enumerate(M):
  if p not in CAS and not p.startswith("S:"): continue
  s=compose(p)
  olds,news=(o,nw) if isinstance(o,list) else ([o],[nw])
  assert all(s.count(x)==1 for x in olds),(n,p)
  for x,y in zip(olds,news): s=s.replace(x,y)
  name=f"m{n}_{p.replace(':','_')}"; open(f'{W}/{name}.w','w').write(s)
  codes=code if isinstance(code,tuple) else (code,)
  print(f"mut\t{name}\t{','.join(str(124 if c is None else c) for c in codes)}")
