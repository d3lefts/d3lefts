#!/usr/bin/env python3
"""Independent exact-rational audit of correlated-star separator upper/lower benchmark."""
from fractions import Fraction as F
from itertools import product,combinations
from collections import defaultdict
from pathlib import Path
import json

def law(m,t):
    n=2*m+1
    return {x:F(1,2)*__import__('math').prod((1+t*x[0]*x[i])/2 for i in range(1,n)) for x in product((-1,1), repeat=n)}

def pin(p,a):
    q={x:w for x,w in p.items() if all(x[i]==v for i,v in a.items())}
    z=sum(q.values(),F(0))
    return {x:w/z for x,w in q.items()} if z else {}

def var(p,f):
    mu=sum((w*f[x] for x,w in p.items()),F(0))
    return sum((w*(f[x]-mu)**2 for x,w in p.items()),F(0))

def condprob(p,ids):
    out=defaultdict(lambda:F(0))
    for x,w in p.items():out[tuple(x[i] for i in ids)]+=w
    return dict(out)

C=defaultdict(int)
def req(k,b):
    C[k]+=1
    if not b:raise AssertionError(f'{k} assertion #{C[k]}')
for m in (1,2,3):
    for t in (F(1,4),F(1,2),F(3,4)):
        p=law(m,t); n=2*m+1
        f={x:sum((F(x[2*j+1]*x[2*j+2],m) for j in range(m)),F(0)) for x in p}
        req('normalization',sum(p.values(),F(0))==1)
        req('variance_benchmark',var(p,f)==(1-t**4)/m)
        req('actual_leaf_correlation',sum((w*x[1]*x[2] for x,w in p.items()),F(0))==t*t)
        for hub in (-1,1):
            ph=pin(p,{0:hub})
            for mask in range(1<<(n-1)):
                selected=[i+1 for i in range(n-1) if mask>>i&1]
                for values in product((-1,1),repeat=len(selected)):
                    pins={0:hub,**dict(zip(selected,values))}
                    pq=pin(p,pins)
                    untouched=sum(not (2*j+1 in selected or 2*j+2 in selected) for j in range(m))
                    req('star_untouched_pair_lower',var(pq,f)>=F(untouched,m*m)*(1-t**4))
                    # Each remaining leaf is independent given hub, even after arbitrary pinned leaves.
                    other=[i for i in range(1,n) if i not in pins]
                    for i in other:
                        marg=condprob(pq,[i]);req('star_conditional_leaf',marg[(1,)]==(1+t*hub)/2)
                    if len(other)>=2:
                        i,j=other[:2]
                        marg=condprob(pq,[i,j]);req('star_conditional_pair_factor',marg[(1,1)]==((1+t*hub)/2)**2)

# Numerical exact sharpness of a dependency-heavy example (one hub, 2m leaves)
m=3;t=F(3,4)
p=law(m,t);f={x:sum((F(x[2*j+1]*x[2*j+2],m) for j in range(m)),F(0)) for x in p}
result={'status':'PASS','assertions':dict(C),'total_assertions':sum(C.values()),'strongly_dependent_example':{'m':m,'t':str(t),'leaf_leaf_correlation':str(t*t),'variance':str(var(p,f)),'eta_half_variance':str(var(p,f)/2)},'interpretation':'Every observer requires E leaf reads >=m/2 to reach eta=(1-t^4)/(2m), even with hub revealed free.'}
Path('/mnt/data/nightfall_dependent_observability/star_audit.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result,indent=2))
