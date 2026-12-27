"""Independent finite-model adversarial checks (not proofs)."""
import numpy as np, itertools
from scipy.optimize import linprog
from math import pi, sqrt
rng=np.random.default_rng(20261110)
dims=(2,3,2)
pts=list(itertools.product(*(range(a) for a in dims)))
n=len(pts); m=len(dims)
changes=np.array([[int(x[i]!=y[i]) for i in range(m)] for x in pts for y in pts]).reshape(n,n,m)
# for given x, sample a fresh value at coordinate i
replace=np.empty((n,m,max(dims)),dtype=int)
for j,x in enumerate(pts):
 for i in range(m):
  for a in range(dims[i]):
   replace[j,i,a]=pts.index((*x[:i],a,*x[i+1:]))

def rows(v):
 result=[]
 for j in range(n):
  res=linprog(np.ones(m),A_ub=-changes[j],b_ub=-np.abs(v[j]-v),bounds=(0,None),method='highs')
  assert res.success
  result.append(res.x)
 return np.array(result)

def influence(v,probs):
 p=np.array([np.prod([probs[i][x[i]] for i in range(m)]) for x in pts])
 out=[]; l1=[]; directed=[]
 for i in range(m):
  vnew=np.array([sum(probs[i][a]*v[replace[j,i,a]] for a in range(dims[i])) for j in range(n)])
  diff2=np.array([sum(probs[i][a]*(v[j]-v[replace[j,i,a]])**2 for a in range(dims[i])) for j in range(n)])
  diffabs=np.array([sum(probs[i][a]*abs(v[j]-v[replace[j,i,a]]) for a in range(dims[i])) for j in range(n)])
  cross=np.array([sum(probs[i][a]*(v[j]==1)*(v[replace[j,i,a]]==0) for a in range(dims[i])) for j in range(n)])
  out.append(.5*np.dot(p,diff2));l1.append(2*np.dot(p,diffabs));directed.append(np.dot(p,cross))
 return p,np.array(out),np.array(l1),np.array(directed)

Klim=pi*pi*2*2/2
cprod=(8/5)**1.5*sqrt(15)/(125*(4-2*sqrt(3))*pi**4)
maxK=0; min_ratio=float('inf'); minA=float('inf'); bcases=0
for trial in range(300):
 probs=[rng.dirichlet(np.full(a,.30)) for a in dims]
 # integer-supported degree-2 function before range scaling
 coeff=[]
 terms=[()] + [(i,) for i in range(m)] + list(itertools.combinations(range(m),2))
 maps={S:rng.normal(size=[dims[i] for i in S]) for S in terms if S}
 v=np.array([sum(maps[S][tuple(x[i] for i in S)] for S in maps) for x in pts])
 v=v/max(1,max(abs(v)))
 p,I,L,cross=influence(v,probs)
 V=np.dot(p,(v-np.dot(p,v))**2)
 r=rows(v)
 maxK=max(maxK,r.sum(axis=1).max())
 min_ratio=min(min_ratio,I.max()/(cprod*V**2.5/2**6))
 # threshold g yields Boolean degree3, tests A and two-valued d=3
 g=(v>np.quantile(v,rng.uniform(.2,.8))).astype(int)
 if 0<g.sum()<n:
  bcases+=1
  p,Ig,_,cross=influence(g,probs)
  rr=rows(g);w=np.exp(rng.normal(size=m))
  denom=np.einsum('ij,kj,ikj,j->ik',rr,rr,changes,w)
  mask=(g[:,None]==1)&(g[None,:]==0)
  lhs=np.sum((p[:,None]*p[None,:])[mask]/denom[mask])
  rhs=np.sum(cross/w)
  minA=min(minA,rhs-lhs)
  assert lhs<=rhs+2e-8,(lhs,rhs)
  Vg=np.dot(p,(g-np.dot(p,g))**2)
  assert Ig.max()>=Vg/3**3-1e-12
 assert maxK<=Klim+1e-7
assert min_ratio>=1-1e-8
import json
print(json.dumps({'seed':20261110,'instances':300,'alphabet':dims,'degree_bound':2,'max_certificate_cost':float(maxK),'certificate_ceiling':float(Klim),'minimum_main_theorem_lhs_rhs_ratio':float(min_ratio),'lemma_A_cases':bcases,'minimum_lemma_A_slack':float(minA),'two_valued_candidate':'max influence >= variance / degree^3','scope_warning':'Small finite random cases and numerical feasibility only; not a proof.'}, indent=2, sort_keys=True))
