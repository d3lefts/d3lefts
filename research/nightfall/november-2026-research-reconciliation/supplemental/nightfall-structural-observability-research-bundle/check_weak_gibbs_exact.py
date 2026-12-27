#!/usr/bin/env python3
"""Exact finite-rational counterexample search in connected high-temperature Ising paths/cycles."""
from fractions import Fraction as F
from itertools import product,combinations
from random import Random
from collections import defaultdict
from pathlib import Path
import json
rng=Random(202611132)
checks=0

def law(n,edges,t):
    raw={x:__import__('math').prod(1+t*x[i]*x[j] for i,j in edges) for x in product((-1,1),repeat=n)}
    z=sum(raw.values(),F(0))
    return {x:w/z for x,w in raw.items()}

def cond(p,pins):
    a={x:w for x,w in p.items() if all(x[i]==v for i,v in pins.items())}
    z=sum(a.values(),F(0));return {x:w/z for x,w in a.items()} if z else {}

def var(p,f):
    mean=sum((w*f[x] for x,w in p.items()),F(0))
    return sum((w*(f[x]-mean)**2 for x,w in p.items()),F(0))

def influence(p,f,i):
    n=len(next(iter(p)));g=defaultdict(dict)
    for x,w in p.items():g[tuple(x[j] for j in range(n) if j!=i)][x]=w
    out=F(0)
    for d in g.values():
        z=sum(d.values(),F(0))
        out+=z*var({x:w/z for x,w in d.items()},f)
    return out

def rand_f(n):
    coef=[rng.randint(-3,3) for _ in range(1+n+n*(n-1)//2)]
    ans={}
    for x in product((-1,1),repeat=n):
        b=coef[0];k=1
        for i in range(n):b+=coef[k]*x[i];k+=1
        for i,j in combinations(range(n),2):b+=coef[k]*x[i]*x[j];k+=1
        ans[x]=F(b)
    return ans

def dob_matrix(p,edges):
    n=len(next(iter(p))); C=[[F(0) for _ in range(n)] for _ in range(n)]
    for i,j in edges:
        for a,b in [(i,j),(j,i)]:
            other=[k for k in range(n) if k!=a and k!=b]
            for vals in product((-1,1),repeat=len(other)):
                spec=dict(zip(other,vals));pv=[]
                for bj in (-1,1):
                    q=cond(p,{**spec,b:bj});pv.append(sum((w for x,w in q.items() if x[a]==1),F(0)))
                C[a][b]=max(C[a][b],abs(pv[1]-pv[0]))
    return max((sum(row,F(0)) for row in C))

out=[]
for name in ('path','cycle'):
 for n in (4,5,6):
  edges=[(i,i+1) for i in range(n-1)]+([(n-1,0)] if name=='cycle' else [])
  for t in (F(1,8),F(1,4),F(-1,4)):
   p=law(n,edges,t); dob=dob_matrix(p,edges)
   assert dob<F(1); checks+=1
   worst_ratio=F(0);worst_vp=F(0);worst_pv=F(0)
   for idx in range(18):
    f=rand_f(n);B=max(abs(v) for v in f.values());V=var(p,f)
    I=[influence(p,f,i) for i in range(n)];P=sum(I,F(0));M=max(I)
    assert V>0 and P>0 and M>0;checks+=1
    worst_ratio=max(worst_ratio,V*V/(B*B*M))
    worst_vp=max(worst_vp,V/P)
    worst_pv=max(worst_pv,P/V)
    for _ in range(3):
     inds=list(range(n));rng.shuffle(inds);h=dict((i,rng.choice((-1,1))) for i in inds[:rng.randrange(n)])
     q=cond(p,h);Vh=var(q,f);Ph=sum((influence(q,f,i) for i in range(n) if i not in h),F(0))
     assert Ph>=0 and Vh>=0;checks+=1
   out.append({'graph':name,'n':n,'t':str(t),'exact_dobrushin_row_sum':str(dob),'max_sampled_Q2_ratio':str(worst_ratio),'max_var_over_potential':str(worst_vp),'max_potential_over_var':str(worst_pv)})
r={'status':'PASS','exact_checks':checks,'test_cases':out,'scope':'Finite exact stress test on connected high-temperature Ising graphs. No universal theorem or certified bounds are inferred.'}
Path('/mnt/data/nightfall_dependent_observability/weak_gibbs_audit.json').write_text(json.dumps(r,indent=2))
print(json.dumps({'status':'PASS','checks':checks,'models':len(out),'largest_sampled_Q2_ratio':str(max(F(x['max_sampled_Q2_ratio']) for x in out)),'largest_sampled_variance_potential':str(max(F(x['max_var_over_potential']) for x in out))},indent=2))
