import hashlib,json
from fractions import Fraction as F
from pathlib import Path
base=Path('sonny_original.json')
assert hashlib.sha256(base.read_bytes()).hexdigest()=='5d58816b4400a923d853d895683bcab7f83ff81dccecc1d912a30df1f10277a1'
orig=json.loads(base.read_text());new=json.loads(Path('certificate.json').read_text())
for z in (orig,new):
  x=list(map(F,z['edges']));r=list(map(F,z['node_densities']))
  assert len(x)==len(r)==5420 and x[0]>0 and all(a<b for a,b in zip(x,x[1:]))
  assert r[0]==r[-1]==0 and all(a>0 for a in r[1:-1])
  m=[rho*(b-a)/2 for rho,a,b in zip(r[1:-1],x[:-2],x[2:])]
  t=sum(q*(a+b+c)/3 for q,a,b,c in zip(m,x[:-2],x[1:-1],x[2:]))
  assert t/sum(m)==F(z['bound'])
  wt=list(map(F,z['b']))
  assert all(w>=0 for w in wt) and sum(w*(len(p)-1) for w,p in zip(wt,z['A'],strict=True)) < sum(m)
assert orig['edges']==new['edges'] and orig['A']==new['A'] and F(new['bound'])<F(orig['bound'])
if Path('search_weights.json').exists():
  items=json.loads(Path('search_weights.json').read_text())['weighted_components']
  trials=[(json.loads(Path(p).read_text()),F(w)) for p,w in items]
  assert sum(w for z,w in trials)==1 and all(w>0 for z,w in trials)
  for z,w in trials: assert z['edges']==new['edges'] and z['A']==new['A']
  for name in ('node_densities','b'):
    for i,v in enumerate(new[name]):
      assert sum(w*F(z[name][i]) for z,w in trials)==F(v)
print('EXACT MOMENT CHECK PASS:',new['bound'])
